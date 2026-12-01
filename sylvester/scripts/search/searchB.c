/* Search B: full orbit analysis of 2 under f(x) = x^2 - x + 1 mod p, for all
 * primes p in [lo, hi).
 *
 * The sequence s_n mod p either hits 0 (exactly once: 0 -> 1 -> 1 -> ...),
 * which happens iff p divides some s_n, or enters a cycle avoiding 0.
 * Brent's cycle detection; the "hare" visits s_2, s_3, ... in order, so the
 * first hare value equal to 0 gives the unique n with p | s_n.
 *
 * For each hit (p | s_n) we lift to mod p^2:  s_k = a_k + p b_k (mod p^2),
 *   a_{k+1} + p b_{k+1} = a_k^2 - a_k + 1 + p b_k (2 a_k - 1)  (mod p^2),
 * i.e. a_{k+1} = (a_k^2 - a_k + 1) mod p,
 *      b_{k+1} = floor((a_k^2 - a_k + 1)/p) + (2a_k - 1) b_k  (mod p).
 * s_n == q p (mod p^2) with q = b_n;  q == 0  <=>  p^2 | s_n.
 *
 * Output: "p n q"  per prime dividing some term;
 *         "# SEG a b nprimes nhits steps" per 10^6-block (b-a = BSEG).
 * usage: searchB lo hi        (lo, hi multiples of BSEG recommended; p < 2^62)
 */
#include "common.h"
#include <omp.h>

#define BSEG 1000000ULL
#define LANES 8

typedef struct { u64 p; u32 n; u64 q; } hit_t;

/* exact q for p | s_n, p odd prime < 2^62 */
static u64 lift_q(u64 p, u32 n) {
    mont_t M = mont_init(p);
    u64 pinv64 = (u64)0 - M.pinv;           /* p^{-1} mod 2^64 */
    u64 xm = M.two, a = 2, b = 0;           /* xm = a R mod p */
    for (u32 k = 1; k < n; k++) {
        u64 t = xm + xm; if (t >= p) t -= p; /* (2a-1) R */
        t = (t >= M.one) ? t - M.one : t + p - M.one;
        u64 bb = mont_redc((u128)b * t, p, M.pinv); /* (2a-1) b mod p */
        u64 xm2 = mont_step(xm, p, M.pinv, M.one);
        u64 a2 = mont_redc(xm2, p, M.pinv);          /* standard rep */
        u64 c = (a * a - a + 1 - a2) * pinv64;       /* exact quotient, mod 2^64 */
        bb += c % p; if (bb >= p) bb -= p;
        b = bb; a = a2; xm = xm2;
    }
    if (a != 0) { fprintf(stderr, "lift_q: a!=0 p=%llu n=%u\n", (unsigned long long)p, n); exit(3); }
    return b;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: %s lo hi\n", argv[0]); return 1; }
    u64 lo = strtoull(argv[1], 0, 10), hi = strtoull(argv[2], 0, 10);
    double t0 = omp_get_wtime();
    size_t nbp; u32 *bp = base_primes((u64)sqrtl((long double)hi) + 2, &nbp);
    u64 nseg = (hi - lo + BSEG - 1) / BSEG;
    u64 tot_pr = 0, tot_hit = 0, done = 0; double tot_steps = 0, last = t0;
    #pragma omp parallel reduction(+:tot_pr,tot_hit,tot_steps)
    {
        u64 *nxt = malloc(nbp * sizeof(u64)), *bits = malloc(BLK_ODDS / 8 + 64);
        u64 *pr = malloc((BSEG / 2 + 2) * sizeof(u64));
        hit_t *H = malloc((BSEG / 2 + 2) * sizeof(hit_t));
        #pragma omp for schedule(dynamic, 1)
        for (u64 s = 0; s < nseg; s++) {
            u64 a0 = lo + s * BSEG, b0 = a0 + BSEG; if (b0 > hi) b0 = hi;
            size_t k = seg_sieve2(a0, b0, bp, nbp, nxt, bits, pr);
            size_t nh = 0, next = 0; double steps = 0;
            /* lane pool */
            u64 P[LANES], I[LANES], O[LANES], T[LANES], X[LANES];
            u32 n[LANES], pw[LANES], lam[LANES]; int act[LANES];
            for (int l = 0; l < LANES; l++) act[l] = 0;
            int nact = 0;
            for (;;) {
                for (int l = 0; l < LANES; l++) if (!act[l] && next < k) {
                    mont_t M = mont_init(pr[next++]);
                    P[l] = M.p; I[l] = M.pinv; O[l] = M.one;
                    T[l] = M.two; X[l] = mont_step(M.two, M.p, M.pinv, M.one);
                    n[l] = 2; pw[l] = 1; lam[l] = 1; act[l] = 1; nact++;
                    if (X[l] == 0) { H[nh].p = P[l]; H[nh].n = 2; nh++; act[l] = 0; nact--; steps += 1; }
                    else if (X[l] == T[l]) { act[l] = 0; nact--; steps += 1; }
                }
                if (nact == 0) break;
                for (int rep = 0; rep < 16; rep++)
                for (int l = 0; l < LANES; l++) {
                    if (!act[l]) continue;
                    if (pw[l] == lam[l]) { T[l] = X[l]; pw[l] <<= 1; lam[l] = 0; }
                    X[l] = mont_step(X[l], P[l], I[l], O[l]); n[l]++; lam[l]++;
                    if (X[l] == 0) { H[nh].p = P[l]; H[nh].n = n[l]; nh++; act[l] = 0; nact--; steps += n[l] - 1; }
                    else if (X[l] == T[l]) { act[l] = 0; nact--; steps += n[l] - 1; }
                }
            }
            for (size_t i = 0; i < nh; i++) H[i].q = lift_q(H[i].p, H[i].n);
            /* sort hits by p (insertion sort; few hits) */
            for (size_t i = 1; i < nh; i++) { hit_t h = H[i]; size_t j = i;
                while (j > 0 && H[j-1].p > h.p) { H[j] = H[j-1]; j--; } H[j] = h; }
            tot_pr += k; tot_hit += nh; tot_steps += steps;
            #pragma omp critical
            {
                for (size_t i = 0; i < nh; i++) {
                    printf("%llu %u %llu", (unsigned long long)H[i].p, H[i].n, (unsigned long long)H[i].q);
                    if (H[i].q == 0) printf("  *** SQUARE DIVISOR ***");
                    if (2ULL * H[i].n - 1 > H[i].p) printf("  !!! violates p>=2n-1");
                    printf("\n");
                }
                printf("# SEG %llu %llu %zu %zu %.0f\n", (unsigned long long)a0,
                       (unsigned long long)b0, k, nh, steps);
                fflush(stdout);
                done++;
                double t = omp_get_wtime();
                if (t - last > 60) { last = t;
                    fprintf(stderr, "[B] %llu/%llu segs %.0fs\n", (unsigned long long)done,
                            (unsigned long long)nseg, t - t0); }
            }
        }
        free(nxt); free(bits); free(pr); free(H);
    }
    printf("# DONE range [%llu, %llu) primes=%llu hits=%llu steps=%.4g time=%.1fs threads=%d\n",
           (unsigned long long)lo, (unsigned long long)hi, (unsigned long long)tot_pr,
           (unsigned long long)tot_hit, tot_steps, omp_get_wtime() - t0, omp_get_max_threads());
    return 0;
}
