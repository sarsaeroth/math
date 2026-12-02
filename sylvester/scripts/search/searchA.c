/* Search A: for every prime p in [lo, hi) (odd, p < 2^63) decide whether
 * p | s_n for some n <= N, where s_1 = 2, s_{k+1} = s_k^2 - s_k + 1.
 * Mod p: s_N == 0 or 1 (mod p)  <=>  p | s_n for some n <= N
 * (because 0 -> 1 -> 1 -> ... and s_n == 1 forces s_{n-1} == 0 or 1, while s_1 = 2 != 1).
 * For each such p we find n and compute s_n mod p^2 exactly (128-bit).
 * Output lines:  p n q  where s_n == q*p (mod p^2); q == 0 means p^2 | s_n.
 *
 * usage: searchA lo hi N [selftest]
 */
#include "common.h"
#include <omp.h>
#include <time.h>

#define SEG (1ULL << 26)
#define LANES 8

static int N;

static void report(FILE *f, u64 p) {
    /* find n by plain iteration mod p */
    mont_t M = mont_init(p);
    u64 x = M.two; int n = 1;
    while (x != 0 && n < N) { x = mont_step(x, M.p, M.pinv, M.one); n++; }
    if (x != 0) { fprintf(stderr, "INTERNAL ERROR p=%llu\n", (unsigned long long)p); exit(2); }
    u128 m = (u128)p * p;
    u128 r = syl_mod128(n, m);
    if (r % p != 0) { fprintf(stderr, "INTERNAL ERROR2 p=%llu\n", (unsigned long long)p); exit(2); }
    u64 q = (u64)(r / p);
    fprintf(f, "%llu %d %llu%s\n", (unsigned long long)p, n, (unsigned long long)q,
            q == 0 ? "  *** SQUARE DIVISOR ***" : "");
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: %s lo hi N\n", argv[0]); return 1; }
    u64 lo = strtoull(argv[1], 0, 10), hi = strtoull(argv[2], 0, 10);
    N = atoi(argv[3]);
    if (hi > (1ULL << 62)) { fprintf(stderr, "hi too large\n"); return 1; }
    double t0 = omp_get_wtime();
    size_t nbp; u32 *bp = base_primes((u64)sqrtl((long double)hi) + 2, &nbp);
    u64 nseg = (hi - lo + SEG - 1) / SEG;
    u64 total_primes = 0, total_hits = 0, done = 0;
    double last = t0;
    /* results collected per segment, printed in order at the end of each block */
    #pragma omp parallel reduction(+:total_primes,total_hits)
    {
        u64 *nxt = malloc(nbp * sizeof(u64)); u64 *bits = malloc(BLK_ODDS / 8 + 64);
        u64 *pr = malloc((SEG / 2 + 2) * sizeof(u64));
        #pragma omp for schedule(dynamic, 1)
        for (u64 s = 0; s < nseg; s++) {
            u64 a = lo + s * SEG, b = a + SEG; if (b > hi) b = hi;
            size_t k = seg_sieve2(a, b, bp, nbp, nxt, bits, pr);
            total_primes += k;
            size_t i = 0;
            for (; i + LANES <= k; i += LANES) {
                u64 P[LANES], I[LANES], O[LANES], X[LANES];
                for (int l = 0; l < LANES; l++) {
                    mont_t M = mont_init(pr[i + l]);
                    P[l] = M.p; I[l] = M.pinv; O[l] = M.one; X[l] = M.two;
                }
                for (int st = 1; st < N; st++)
                    for (int l = 0; l < LANES; l++)
                        X[l] = mont_step(X[l], P[l], I[l], O[l]);
                for (int l = 0; l < LANES; l++)
                    if (X[l] == 0 || X[l] == O[l]) {
                        total_hits++;
                        #pragma omp critical
                        { report(stdout, P[l]); fflush(stdout); }
                    }
            }
            for (; i < k; i++) {
                mont_t M = mont_init(pr[i]);
                u64 x = M.two;
                for (int st = 1; st < N; st++) x = mont_step(x, M.p, M.pinv, M.one);
                if (x == 0 || x == M.one) {
                    total_hits++;
                    #pragma omp critical
                    { report(stdout, M.p); fflush(stdout); }
                }
            }
            #pragma omp atomic
            done++;
            if (omp_get_thread_num() == 0) {
                double t = omp_get_wtime();
                if (t - last > 60) {
                    last = t;
                    fprintf(stderr, "[A] %llu/%llu segments, %.0fs elapsed\n",
                            (unsigned long long)done, (unsigned long long)nseg, t - t0);
                }
            }
        }
        free(nxt); free(bits); free(pr);
    }
    printf("# DONE range [%llu, %llu) N=%d primes=%llu hits=%llu time=%.1fs threads=%d\n",
           (unsigned long long)lo, (unsigned long long)hi, N,
           (unsigned long long)total_primes, (unsigned long long)total_hits,
           omp_get_wtime() - t0, omp_get_max_threads());
    return 0;
}
