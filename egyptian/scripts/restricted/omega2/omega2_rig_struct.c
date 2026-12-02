/* omega2_rig_struct.c -- "structured" BEG certificates for primes p in (X1, X2], verifiable in o(p) time.
 *
 * Need (BEG lemma): a set W of primes s < p (not reserved) whose classes s^{-1} mod p have subset sums
 * covering Z/p; then U_p / P_new <= (1/p) sum_{s in W} 1/s.
 *
 * Certificate.  Let s0 = largest prime < p and, for an integer e in [1, p-1], s(e) := s0 * e^{-1} mod p,
 * so that s(e)^{-1} == e * s0^{-1} (mod p).  If E is a set of integers in [1, p-1] whose INTEGER subset
 * sums contain p consecutive integers, then {s(e)^{-1} : e in E} = s0^{-1} * E has subset sums covering
 * Z/p.  We need every s(e), e in E, to be a prime (distinct e give distinct s(e)).
 *  - seed: E_seed = { e <= E0 : s(e) prime, s(e) >= 0.9 p }; the subset sums of E_seed are computed by an
 *    integer bitset and the longest run of consecutive sums [A, B] is taken;
 *  - chain: while B - A + 1 < p, add e' in (E0, B - A + 1] (largest such with s(e') prime >= p/2):
 *    the subset sums then contain [A, B + e'].
 * Checks done for every element: s(e) * e == s0 (mod p) by direct multiplication, s(e) prime (sieve
 * bitmap), s(e) < p, s(e) >= p/2.  (Reserved partners of pool/star centres are all <= 10^7 < p/2.)
 *
 * Exact accounting as in omega2_rig_window.c: d_p = ceil(2^32 * sum_{s} ceil(2^64/s) / p), units 2^-96.
 * usage: ./omega2_rig_struct X1 X2 [verbose_every]     (OpenMP; OMP_NUM_THREADS sets the threads)
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static uint8_t *bm; /* odd-only prime bitmap: bit i <-> 2i+1 */
static inline int isp(u64 n) { if (n < 3) return n == 2; if (!(n & 1)) return 0; u64 i = n >> 1; return (bm[i >> 3] >> (i & 7)) & 1; }
static u64 inv_mod(u64 a, u64 p) {
    int64_t t = 0, nt = 1, r = (int64_t)p, nr = (int64_t)(a % p);
    while (nr) { int64_t q = r / nr, tmp; tmp = t - q * nt; t = nt; nt = tmp; tmp = r - q * nr; r = nr; nr = tmp; }
    if (t < 0) t += (int64_t)p; return (u64)t;
}
static void pr128(u128 x) { char b[64]; int n = 0; if (!x) b[n++] = '0'; while (x) { b[n++] = '0' + (int)(x % 10); x /= 10; } while (n) putchar(b[--n]); }
static inline u128 cs(u64 s) { return (((u128)1) << 64) / s + (((((u128)1) << 64) % s) ? 1 : 0); }

int main(int argc, char **argv) {
    u64 X1 = strtoull(argv[1], 0, 10), X2 = strtoull(argv[2], 0, 10);
    long vev = argc > 3 ? atol(argv[3]) : 0;
    /* sieve odd numbers up to X2 */
    u64 nb = X2 / 2 + 1; bm = malloc(nb / 8 + 1); memset(bm, 0xff, nb / 8 + 1);
    bm[0] &= ~1; /* 1 is not prime */
    for (u64 q = 3; q * q <= X2; q += 2) if (isp(q)) for (u64 x = q * q; x <= X2; x += 2 * q) { u64 i = x >> 1; bm[i >> 3] &= ~(1 << (i & 7)); }
    fprintf(stderr, "sieve done\n");
    u64 nthr = omp_get_max_threads();
    u128 *Dt = calloc(nthr, sizeof(u128)); u64 *npt = calloc(nthr, 8), *kmt = calloc(nthr, 8), *ktt = calloc(nthr, 8);
    u64 *seedmax = calloc(nthr, 8); int fail = 0;
    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        u64 Ecap = 1 << 20; u64 *inv = malloc(Ecap * 8); u64 *Es = malloc(4096 * 8), *Ss = malloc(4096 * 8);
        u64 *bits = 0; u64 bcap = 0;
        #pragma omp for schedule(dynamic, 4096)
        for (u64 p = X1 + 1 + (X1 % 2 == 1); p <= X2; p += 2) {
            if (!isp(p) || fail) continue;
            u64 s0 = p - 2; while (!isp(s0)) s0 -= 2;
            u64 E0 = 4096, A = 0, B = 0, ns = 0; u128 C = 0;
            for (;;) {
                if (E0 >= p || E0 > Ecap) { fail = 1; fprintf(stderr, "seed failure p=%lu\n", p); break; }
                inv[1] = 1; ns = 0; C = 0; u64 sum = 0;
                for (u64 e = 2; e <= E0; e++) inv[e] = (p - (p / e) * inv[p % e] % p) % p;
                for (u64 e = 1; e <= E0; e++) {
                    u64 s = (u64)((u128)s0 * inv[e] % p);
                    if (10 * s < 9 * p || !isp(s)) continue;
                    if ((u64)((u128)s * e % p) != s0) { fail = 1; fprintf(stderr, "check failed p=%lu e=%lu\n", p, e); }
                    if (ns >= 4096) break;
                    Es[ns] = e; Ss[ns] = s; ns++; sum += e; C += cs(s);
                }
                /* subset sums of seed, bitset over [0, sum] */
                u64 nw = sum / 64 + 2;
                if (nw > bcap) { free(bits); bcap = nw * 2; bits = malloc(bcap * 8); }
                memset(bits, 0, nw * 8); bits[0] = 1;
                for (u64 a = 0; a < ns; a++) {
                    u64 e = Es[a], ws = e >> 6, bs = e & 63;
                    for (long w = (long)nw - 1; w >= (long)ws; w--) {
                        u64 v = bits[w - ws] << bs; if (bs && w - (long)ws - 1 >= 0) v |= bits[w - ws - 1] >> (64 - bs);
                        bits[w] |= v;
                    }
                }
                /* longest run of ones in [0, sum] */
                u64 bestA = 0, bestL = 0, runA = 0, runL = 0;
                for (u64 x = 0; x <= sum; ) {
                    if ((x & 63) == 0 && x + 63 <= sum && bits[x >> 6] == ~(u64)0) { if (!runL) runA = x; runL += 64; x += 64; if (runL > bestL) { bestL = runL; bestA = runA; } continue; }
                    if ((bits[x >> 6] >> (x & 63)) & 1) { if (!runL) runA = x; runL++; if (runL > bestL) { bestL = runL; bestA = runA; } }
                    else runL = 0;
                    x++;
                }
                A = bestA; B = bestA + bestL - 1;
                if (bestL > 4 * E0) break;
                E0 *= 2;
            }
            if (fail) continue;
            u64 k = ns;
            if (ns > seedmax[tid]) seedmax[tid] = ns;
            /* chain */
            while (B - A + 1 < p) {
                u64 e = B - A + 1; if (e > p - 1) e = p - 1;
                for (;; e--) {
                    if (e <= E0) { fail = 1; fprintf(stderr, "chain failure p=%lu\n", p); break; }
                    u64 s = (u64)((u128)s0 * inv_mod(e, p) % p);
                    if (2 * s < p || !isp(s)) continue;
                    if ((u64)((u128)s * e % p) != s0) { fail = 1; fprintf(stderr, "check failed p=%lu\n", p); }
                    C += cs(s); k++; B += e;
                    if (k < 4096) { Es[k - 1] = e; Ss[k - 1] = s; }
                    break;
                }
                if (fail) break;
            }
            if (fail) continue;
            Dt[tid] += ((C << 32) + p - 1) / p; npt[tid]++; ktt[tid] += k; if (k > kmt[tid]) kmt[tid] = k;
            if (vev && npt[tid] % vev == 1) {
                #pragma omp critical
                { printf("CERT %lu %lu %lu", p, s0, k); for (u64 a = 0; a < k && a < 4096; a++) printf(" %lu:%lu", Es[a], Ss[a]); printf("\n"); fflush(stdout); }
            }
        }
    }
    if (fail) { printf("FAILED\n"); return 1; }
    u128 D = 0; u64 np = 0, km = 0, kt = 0, sm = 0;
    for (u64 t = 0; t < nthr; t++) { D += Dt[t]; np += npt[t]; kt += ktt[t]; if (kmt[t] > km) km = kmt[t]; if (seedmax[t] > sm) sm = seedmax[t]; }
    printf("RESULT_STRUCT (%lu,%lu]: primes=%lu elements=%lu (avg %.2f, max %lu, max seed %lu) D=", X1, X2, np, kt, (double)kt / np, km, sm);
    pr128(D); printf(" bound=D/2^96=%.9e\n", (double)D / 79228162514264337593543950336.0);
    return 0;
}
