/* omega2_rig_window.c -- independent, exact re-check of the BEG window bounds (Theorem 3).
 *
 * For every prime p in (XS, X2]: take the primes s < p in decreasing order (skipping s in RES(p),
 * the reserved partners of p if p is a pool centre -- read from a file, may be empty), and add the
 * residues r = s^{-1} mod p one at a time to a subset-sum set S in Z/p (S starts as {0}) until
 * S = Z/p.  The used primes form the window W_p, k_p = |W_p|.
 *
 * Arithmetic is exact: for each s we use c(s) = ceil(2^64 / s) >= 2^64/s, the window value
 * C_p = sum_{s in W_p} c(s) (exact integer), and the contribution
 *     d_p = ceil(C_p * 2^32 / p)      (units 2^-96),   so that   (1/p) sum_{s in W_p} 1/s <= d_p / 2^96.
 * The total D = sum d_p is printed exactly (decimal integer); the caller converts D/2^96.
 * With -v, each line "p k lowest d_p" is printed (for the exact cross-check of p <= 1e5 in Python).
 *
 * The subset-sum set is kept as a list while small (|S| < p/32) and as a cyclic bitset afterwards.
 *
 * usage: ./omega2_rig_window XS X2 [resfile|-] [-v]
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;

static u64 inv_mod(u64 a, u64 p) { /* p prime, 0<a<p */
    int64_t t = 0, nt = 1, r = (int64_t)p, nr = (int64_t)(a % p);
    while (nr) { int64_t q = r / nr, tmp;
        tmp = t - q * nt; t = nt; nt = tmp;
        tmp = r - q * nr; r = nr; nr = tmp; }
    if (r != 1) { fprintf(stderr, "not invertible\n"); exit(1); }
    if (t < 0) t += (int64_t)p;
    return (u64)t;
}

static u64 *S, *T; static int32_t *L;
static inline u64 get64(const u64 *a, long off) {
    if (off <= -64) return 0;
    if (off < 0) return a[0] << (-off);
    long q = off >> 6; int b = off & 63;
    u64 v = a[q] >> b;
    if (b) v |= a[q + 1] << (64 - b);
    return v;
}

/* returns 1 if S became full */
static int add_dense(u64 p, u64 r, long nw) {
    long w; u64 cnt = 0;
    for (w = 0; w < nw; w++) {
        u64 v = S[w] | get64(S, 64 * w - (long)r);
        if (64 * w < (long)r) v |= get64(S, 64 * w + (long)p - (long)r);
        T[w] = v;
    }
    if (p & 63) T[nw - 1] &= (((u64)1) << (p & 63)) - 1;
    for (w = 0; w < nw; w++) cnt += __builtin_popcountll(T[w]);
    u64 *x = S; S = T; T = x;
    return cnt == p;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage\n"); return 1; }
    u64 XS = strtoull(argv[1], 0, 10), X2 = strtoull(argv[2], 0, 10);
    const char *resf = argc > 3 ? argv[3] : "-";
    int verbose = argc > 4 && !strcmp(argv[4], "-v");
    /* sieve to X2 */
    char *isc = calloc(X2 + 1, 1); u64 i, j;
    isc[0] = isc[1] = 1;
    for (i = 2; i * i <= X2; i++) if (!isc[i]) for (j = i * i; j <= X2; j += i) isc[j] = 1;
    u64 np = 0; for (i = 2; i <= X2; i++) if (!isc[i]) np++;
    u64 *P = malloc(np * sizeof(u64)); np = 0;
    for (i = 2; i <= X2; i++) if (!isc[i]) P[np++] = i;
    free(isc);
    /* reserved partners: lines "h n a1 .. an" */
    u64 *rh = 0; u64 (*rp)[32] = 0; int *rn = 0; long nres = 0;
    if (strcmp(resf, "-")) {
        FILE *f = fopen(resf, "r"); long cap = 1024; rh = malloc(cap * 8); rp = malloc(cap * sizeof *rp); rn = malloc(cap * sizeof(int));
        u64 h; int n;
        while (fscanf(f, "%lu %d", &h, &n) == 2) {
            if (nres == cap) { cap *= 2; rh = realloc(rh, cap * 8); rp = realloc(rp, cap * sizeof *rp); rn = realloc(rn, cap * sizeof(int)); }
            rh[nres] = h; rn[nres] = n; for (int k = 0; k < n; k++) if (fscanf(f, "%lu", &rp[nres][k]) != 1) return 2;
            nres++;
        }
        fclose(f);
    }
    long nwmax = (long)(X2 / 64 + 4);
    S = calloc(nwmax, 8); T = calloc(nwmax, 8); L = malloc((X2 + 1) * sizeof(int32_t));
    u128 D = 0; u64 cnt = 0, kmax = 0, lowmin = ~(u64)0;
    for (u64 ip = 0; ip < np; ip++) {
        u64 p = P[ip]; if (p <= XS) continue;
        long resi = -1;
        for (long a = 0; a < nres; a++) if (rh[a] == p) { resi = a; break; }
        long nw = (long)((p + 63) / 64);
        memset(S, 0, (nw + 2) * 8); memset(T, 0, (nw + 2) * 8);
        S[0] = 1; long m = 1; L[0] = 0; int dense = 0;
        u128 C = 0; u64 k = 0, low = 0; long js = (long)ip - 1; int full = 0;
        while (!full) {
            if (js < 0) { fprintf(stderr, "ran out of primes at p=%lu\n", p); return 3; }
            u64 s = P[js--];
            if (resi >= 0) { int skip = 0; for (int a = 0; a < rn[resi]; a++) if (rp[resi][a] == s) skip = 1; if (skip) continue; }
            u64 r = inv_mod(s, p);
            C += (u128)(((u128)1 << 64) / s) + ((((u128)1 << 64) % s) ? 1 : 0);
            k++; low = s;
            if (!dense) {
                long m0 = m;
                for (long a = 0; a < m0; a++) {
                    u64 y = (u64)L[a] + r; if (y >= p) y -= p;
                    if (!((S[y >> 6] >> (y & 63)) & 1)) { S[y >> 6] |= ((u64)1) << (y & 63); L[m++] = (int32_t)y; }
                }
                if ((u64)m == p) full = 1;
                else if ((u64)m * 32 > p) dense = 1;
            } else full = add_dense(p, r, nw);
        }
        u128 d = ((C << 32) + p - 1) / p;
        D += d; cnt++; if (k > kmax) kmax = k; if (low < lowmin) lowmin = low;
        if (verbose) printf("%lu %lu %lu %llu\n", p, k, low, (unsigned long long)d);
    }
    /* print D exactly in decimal */
    char buf[64]; int bl = 0; u128 x = D; if (!x) buf[bl++] = '0';
    while (x) { buf[bl++] = '0' + (int)(x % 10); x /= 10; }
    printf("RESULT XS=%lu X2=%lu primes=%lu kmax=%lu lowest_window_prime=%lu D=", XS, X2, cnt, kmax, lowmin);
    while (bl) putchar(buf[--bl]);
    printf("  (bound = D/2^96 = %.9e)\n", (double)D / 79228162514264337593543950336.0);
    return 0;
}
