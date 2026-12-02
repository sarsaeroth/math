/* omega2_rig_pools.c -- p-star pools for every prime p in (XS, X2], with V0 = primes <= 37.
 *
 * A p-star is (h, p, W): W a nonempty subset of V0, n = P_W + p N_W  (N_W = sum_{u in W} P_W/u),
 * n = m * h with h prime.  Its unit fractions 1/(hp), 1/(hu) (u in W) sum to w = m/(p P_W), which has
 * no h in the denominator, and p*w == h^{-1} (mod p).  (See omega2_note.md, Theorem 3.)
 *
 * Candidates: for W in order of decreasing P_W, n is split as m * R with m the part of n composed of
 * primes <= 1000 (trial division) and R the rest; a candidate needs  HMIN < R < 2^64, R prime
 * (deterministic Miller-Rabin for 64-bit integers, bases 2,325,9375,28178,450775,9780504,1795265022),
 * m < 2^30, R not a centre of the base G (file of G centres) and not used before (in this process).
 * The candidates are sorted by weight m/(p P_W) and added greedily until the subset sums of their
 * classes h^{-1} mod p cover Z/p (bitset, as in omega2_rig_window.c).  c_p := total weight of the
 * chosen stars (an upper bound for the cheapest set matching any class).
 *
 * Exact accounting: d_p = sum ceil(m * 2^96 / (p P_W)) (units 2^-96), total D = sum d_p.
 * Output: text summary on stdout; binary certificate (per p: u32 p, u8 k, then k * (u64 h, u16 Wmask)).
 * usage: ./omega2_rig_pools XS X2 gcentres.txt HMIN outfile.bin
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static const int V0[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
#define NW 4096
static u64 PW[NW], NWv[NW]; static int ord[NW];
static int smallp[200], nsp = 0;
static unsigned short PWm[NW][200], NWm[NW][200];

static u64 mulmod(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }
static u64 powmod(u64 a, u64 e, u64 m) { u64 r = 1; a %= m; while (e) { if (e & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); e >>= 1; } return r; }
static int isprime64(u64 n) {
    if (n < 2) return 0;
    static const u64 sp[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (int i = 0; i < 12; i++) { if (n == sp[i]) return 1; if (n % sp[i] == 0) return 0; }
    u64 d = n - 1; int s = 0; while (!(d & 1)) { d >>= 1; s++; }
    static const u64 B[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
    for (int i = 0; i < 7; i++) {
        u64 a = B[i] % n; if (a == 0) continue;
        u64 x = powmod(a, d, n); if (x == 1 || x == n - 1) continue;
        int ok = 0; for (int r = 1; r < s; r++) { x = mulmod(x, x, n); if (x == n - 1) { ok = 1; break; } }
        if (!ok) return 0;
    }
    return 1;
}
static u64 inv_mod(u64 a, u64 p) {
    int64_t t = 0, nt = 1, r = (int64_t)p, nr = (int64_t)(a % p);
    while (nr) { int64_t q = r / nr, tmp; tmp = t - q * nt; t = nt; nt = tmp; tmp = r - q * nr; r = nr; nr = tmp; }
    if (t < 0) t += (int64_t)p; return (u64)t;
}
/* hash set of used centres */
#define HS (1u << 25)
static u64 *hs;
static int hs_has(u64 h) { u64 i = (h * 0x9E3779B97F4A7C15ull) >> 39; while (hs[i]) { if (hs[i] == h) return 1; i = (i + 1) & (HS - 1); } return 0; }
static void hs_add(u64 h) { u64 i = (h * 0x9E3779B97F4A7C15ull) >> 39; while (hs[i]) { if (hs[i] == h) return; i = (i + 1) & (HS - 1); } hs[i] = h; }
/* bitset coverage */
static u64 *S, *T; static int32_t *L;
static inline u64 get64(const u64 *a, long off) {
    if (off <= -64) return 0; if (off < 0) return a[0] << (-off);
    long q = off >> 6; int b = off & 63; u64 v = a[q] >> b; if (b) v |= a[q + 1] << (64 - b); return v;
}
static int add_dense(u64 p, u64 r, long nw) {
    u64 cnt = 0;
    for (long w = 0; w < nw; w++) { u64 v = S[w] | get64(S, 64 * w - (long)r); if (64 * w < (long)r) v |= get64(S, 64 * w + (long)p - (long)r); T[w] = v; }
    if (p & 63) T[nw - 1] &= (((u64)1) << (p & 63)) - 1;
    for (long w = 0; w < nw; w++) cnt += __builtin_popcountll(T[w]);
    u64 *x = S; S = T; T = x; return cnt == p;
}
typedef struct { u64 h, m; int W; } cand;
static u64 cur_p;
static int cmpc(const void *a, const void *b) { /* weight m/(p P_W): compare m1*PW2 vs m2*PW1 */
    const cand *x = a, *y = b; u128 l = (u128)x->m * PW[y->W], r = (u128)y->m * PW[x->W];
    return l < r ? -1 : l > r ? 1 : (x->h < y->h ? -1 : 1);
}
static int cmpW(const void *a, const void *b) { u64 x = PW[*(const int *)a], y = PW[*(const int *)b]; return x > y ? -1 : x < y ? 1 : 0; }
static void pr128(FILE *f, u128 x) { char b[64]; int n = 0; if (!x) b[n++] = '0'; while (x) { b[n++] = '0' + (int)(x % 10); x /= 10; } while (n) fputc(b[--n], f); }

int main(int argc, char **argv) {
    u64 XS = strtoull(argv[1], 0, 10), X2 = strtoull(argv[2], 0, 10);
    const char *gf = argv[3]; u64 HMIN = strtoull(argv[4], 0, 10); FILE *out = fopen(argv[5], "wb");
    hs = calloc(HS, 8);
    { FILE *f = fopen(gf, "r"); char line[512]; long ng = 0;
      while (fgets(line, sizeof line, f)) { u64 r = strtoull(line, 0, 10); hs_add(r); ng++; } fclose(f);
      fprintf(stderr, "loaded %ld G centres\n", ng); }
    for (int q = 2; q <= 1000; q++) { int pr = 1; for (int d = 2; d * d <= q; d++) if (q % d == 0) pr = 0; if (pr) smallp[nsp++] = q; }
    for (int W = 1; W < NW; W++) {
        u64 P = 1; for (int i = 0; i < 12; i++) if (W >> i & 1) P *= V0[i];
        u64 N = 0; for (int i = 0; i < 12; i++) if (W >> i & 1) N += P / V0[i];
        PW[W] = P; NWv[W] = N; ord[W - 1] = W;
        for (int j = 0; j < nsp; j++) { PWm[W][j] = P % smallp[j]; NWm[W][j] = N % smallp[j]; }
    }
    qsort(ord, NW - 1, sizeof(int), cmpW);
    /* primes up to X2 */
    char *isc = calloc(X2 + 1, 1); isc[0] = isc[1] = 1;
    for (u64 i = 2; i * i <= X2; i++) if (!isc[i]) for (u64 j = i * i; j <= X2; j += i) isc[j] = 1;
    long nwmax = (long)(X2 / 64 + 4); S = calloc(nwmax, 8); T = calloc(nwmax, 8); L = malloc((X2 + 1) * sizeof(int32_t));
    cand *C = malloc(sizeof(cand) * NW);
    u128 D = 0; u64 np = 0, kmax = 0, totk = 0; u128 dmax = 0; u64 pmax = 0;
    for (u64 p = XS + 1; p <= X2; p++) {
        if (isc[p] || p <= 37) continue;
        cur_p = p; int nc = 0, wi = 0, full = 0; u64 k = 0; u128 dp = 0;
        u64 chosen_h[256]; int chosen_W[256];
        int want = 64;
        while (!full) {
            /* generate candidates up to `want` */
            while (nc < want && wi < NW - 1) {
                int W = ord[wi++];
                u128 n = (u128)PW[W] + (u128)p * NWv[W]; u64 m = 1; int bad = 0;
                for (int j = 0; j < nsp; j++) {
                    int q = smallp[j];
                    if ((PWm[W][j] + (p % q) * NWm[W][j]) % q) continue;
                    while (n % q == 0) { n /= q; m *= q; if (m >= (1u << 30)) { bad = 1; break; } }
                    if (bad) break;
                }
                if (bad || n >> 64) continue;
                u64 R = (u64)n;
                if (R <= HMIN || hs_has(R) || !isprime64(R)) continue;
                C[nc].h = R; C[nc].m = m; C[nc].W = W; nc++;
            }
            qsort(C, nc, sizeof(cand), cmpc);
            /* greedy coverage */
            long nw = (long)((p + 63) / 64);
            memset(S, 0, (nw + 2) * 8); memset(T, 0, (nw + 2) * 8);
            S[0] = 1; long msz = 1; L[0] = 0; int dense = 0; k = 0; dp = 0;
            for (int c = 0; c < nc && !full; c++) {
                if (hs_has(C[c].h)) continue;
                { int dup = 0; for (u64 a = 0; a < k; a++) if (chosen_h[a] == C[c].h) dup = 1; if (dup) continue; }
                u64 r = inv_mod(C[c].h % p, p);
                chosen_h[k] = C[c].h; chosen_W[k] = C[c].W; k++;
                if (k >= 255) { fprintf(stderr, "too many at %lu\n", p); return 3; }
                u128 num = ((u128)C[c].m) << 96, den = (u128)p * PW[C[c].W];
                dp += (num + den - 1) / den;
                if (!dense) {
                    long m0 = msz;
                    for (long a = 0; a < m0; a++) { u64 y = (u64)L[a] + r; if (y >= p) y -= p;
                        if (!((S[y >> 6] >> (y & 63)) & 1)) { S[y >> 6] |= ((u64)1) << (y & 63); L[msz++] = (int32_t)y; } }
                    if ((u64)msz == p) full = 1; else if ((u64)msz * 32 > p) dense = 1;
                } else full = add_dense(p, r, nw);
            }
            if (!full) {
                if (wi >= NW - 1) { fprintf(stderr, "NO COVER at p=%lu (nc=%d)\n", p, nc); return 2; }
                want *= 2;
            }
        }
        for (u64 a = 0; a < k; a++) hs_add(chosen_h[a]);
        uint32_t p32 = (uint32_t)p; uint8_t k8 = (uint8_t)k;
        fwrite(&p32, 4, 1, out); fwrite(&k8, 1, 1, out);
        for (u64 a = 0; a < k; a++) { unsigned short w16 = (unsigned short)chosen_W[a]; fwrite(&chosen_h[a], 8, 1, out); fwrite(&w16, 2, 1, out); }
        D += dp; np++; totk += k; if (k > kmax) kmax = k; if (dp > dmax) { dmax = dp; pmax = p; }
    }
    fclose(out);
    printf("RESULT_POOLS (%lu,%lu]: primes=%lu stars=%lu kmax=%lu max_c_p=%.4e at p=%lu D=", XS, X2, np, totk, kmax,
           (double)dmax / 79228162514264337593543950336.0, pmax);
    pr128(stdout, D); printf(" bound=D/2^96=%.9e\n", (double)D / 79228162514264337593543950336.0);
    return 0;
}
