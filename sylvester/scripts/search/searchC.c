/* Search C: critical orbit c_k = f^k(1/2) of f(x) = x^2 - x + 1 mod p, for all
 * odd primes p in [lo, hi)  (adapted from computation/searchB.c; only the seed
 * and the lift differ).
 *
 * c_0 = 1/2 = (p+1)/2 mod p.  C_k = 4^{2^{k-1}} c_k, so for odd p:
 *   p | C_k <=> c_k == 0 (mod p),   p^2 | C_k <=> c_k == 0 (mod p^2).
 * 0 is not periodic (0 -> 1 -> 1), so the orbit hits 0 at most once and
 * strictly before it cycles.  Brent's cycle detection; the hare visits
 * c_1, c_2, ... in order, so the first hare value 0 gives the unique k.
 *
 * Lift: c_j = a_j + p b_j (mod p^2), c_0 = (p^2+1)/2: a_0 = (p+1)/2, b_0 = (p-1)/2;
 *   a_{j+1} = (a_j^2 - a_j + 1) mod p,
 *   b_{j+1} = floor((a_j^2 - a_j + 1)/p) + (2a_j - 1) b_j  (mod p).
 * c_k == q p (mod p^2), q = b_k.  q == 0 <=> p^2 | C_k.
 * C_k mod p^2 = p * r with r = 4^{2^{k-1}} q mod p.
 *
 * Output: "p k q r" per prime dividing some C_k;
 *         "# SEG a b nprimes nhits steps" per block.
 * usage: searchC lo hi        (p < 2^31 so that a*a fits in 64 bits in the lift)
 */
#include "common.h"
#include <omp.h>

#define BSEG 1000000ULL
#define LANES 8

typedef struct { u64 p; u32 n; u64 q, r; } hit_t;

static u64 mulmod64(u64 a, u64 b, u64 p) { return (u64)((u128)a * b % p); }

/* exact q for p | c_n */
static void lift_q(u64 p, u32 n, u64 *qo, u64 *ro) {
    u64 a = (p + 1) / 2, b = (p - 1) / 2;
    for (u32 k = 0; k < n; k++) {
        u128 v = (u128)a * a - a + 1;                    /* exact */
        u64 a2 = (u64)(v % p), c = (u64)(v / p) % p;
        u64 bb = (mulmod64((2 * a + p - 1) % p, b, p) + c) % p;
        a = a2; b = bb;
    }
    if (a != 0) { fprintf(stderr, "lift_q: a!=0 p=%llu n=%u\n", (unsigned long long)p, n); exit(3); }
    /* r = 4^{2^{n-1}} q mod p */
    u64 f = 4 % p;
    for (u32 k = 1; k < n; k++) f = mulmod64(f, f, p);
    *qo = b; *ro = mulmod64(f, b, p);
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
            u64 P[LANES], I[LANES], O[LANES], T[LANES], X[LANES];
            u32 n[LANES], pw[LANES], lam[LANES]; int act[LANES];
            for (int l = 0; l < LANES; l++) act[l] = 0;
            int nact = 0;
            for (;;) {
                for (int l = 0; l < LANES; l++) if (!act[l] && next < k) {
                    mont_t M = mont_init(pr[next++]);
                    P[l] = M.p; I[l] = M.pinv; O[l] = M.one;
                    /* 1/2 in Montgomery form: R/2 mod p */
                    T[l] = (M.one & 1) ? (M.one + M.p) / 2 : M.one / 2;
                    X[l] = mont_step(T[l], M.p, M.pinv, M.one);  /* c_1 */
                    n[l] = 1; pw[l] = 1; lam[l] = 1; act[l] = 1; nact++;
                    if (X[l] == 0) { H[nh].p = P[l]; H[nh].n = 1; nh++; act[l] = 0; nact--; steps += 1; }
                    else if (X[l] == T[l]) { act[l] = 0; nact--; steps += 1; }
                }
                if (nact == 0) break;
                for (int rep = 0; rep < 16; rep++)
                for (int l = 0; l < LANES; l++) {
                    if (!act[l]) continue;
                    if (pw[l] == lam[l]) { T[l] = X[l]; pw[l] <<= 1; lam[l] = 0; }
                    X[l] = mont_step(X[l], P[l], I[l], O[l]); n[l]++; lam[l]++;
                    if (X[l] == 0) { H[nh].p = P[l]; H[nh].n = n[l]; nh++; act[l] = 0; nact--; steps += n[l]; }
                    else if (X[l] == T[l]) { act[l] = 0; nact--; steps += n[l]; }
                }
            }
            for (size_t i = 0; i < nh; i++) lift_q(H[i].p, H[i].n, &H[i].q, &H[i].r);
            for (size_t i = 1; i < nh; i++) { hit_t h = H[i]; size_t j = i;
                while (j > 0 && H[j-1].p > h.p) { H[j] = H[j-1]; j--; } H[j] = h; }
            tot_pr += k; tot_hit += nh; tot_steps += steps;
            #pragma omp critical
            {
                for (size_t i = 0; i < nh; i++) {
                    printf("%llu %u %llu %llu", (unsigned long long)H[i].p, H[i].n,
                           (unsigned long long)H[i].q, (unsigned long long)H[i].r);
                    if (H[i].q == 0) printf("  *** SQUARE DIVISOR ***");
                    printf("\n");
                }
                printf("# SEG %llu %llu %zu %zu %.0f\n", (unsigned long long)a0,
                       (unsigned long long)b0, k, nh, steps);
                fflush(stdout);
                done++;
                double t = omp_get_wtime();
                if (t - last > 60) { last = t;
                    fprintf(stderr, "[C] %llu/%llu segs %.0fs\n", (unsigned long long)done,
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
