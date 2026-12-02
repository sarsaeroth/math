/* omega2_rig_ehtail.c -- exact-integer upper bound for the Erdos-Heilbronn part of Theorem 3.
 *
 * For each prime p in (X2, L]:  K_p = isqrt(4p-3) + 1  (so K_p^2 > 4p-3, i.e. K_p >= sqrt(4p-3)),
 * W_p = the K_p largest primes s < p.  By Dias da Silva-Hamidoune / Alon-Nathanson-Ruzsa
 * (|h^A| >= min(p, hK - h^2 + 1); take h = floor(K/2)) the subset sums of any K_p distinct
 * nonzero residues cover Z/p, so U_p/P_new <= (1/p) sum_{s in W_p} 1/s.
 *
 * Exact arithmetic: c(s) = ceil(2^64/s); C_p = sum_{s in W_p} c(s) via exact prefix sums
 * (unsigned __int128); d_p = ceil(C_p * 2^32 / p); total D = sum d_p; bound = D / 2^96 (rounded up
 * at every step, so it is a rigorous upper bound).  Also checks that every window lies above 10^5
 * (so reserved partners of pool/star centres, all <= 10^5, are never in a window).
 * Partial totals are printed at each power of 10 and at L.
 *
 * Mode "bal" (optional 3rd argument): Balandraud (Israel J. Math. 188 (2012)): if A in Z/p has
 * A cap (-A) empty then |Sigma(A)| >= min(p, 1 + |A|(|A|+1)/2).  For window primes s, t > p/2 one has
 * s + t not = 0 mod p, so A = {s^-1} (times a unit) satisfies the hypothesis; we take the least K with
 * K(K+1) >= 2p and check that every window lies above p/2.
 *
 * usage: ./omega2_rig_ehtail X2 L [bal]
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
#define RB (1u<<21)
static u128 pre[RB]; static u64 pr[RB];
static void pr128(u128 x) { char b[64]; int n = 0; if (!x) b[n++] = '0'; while (x) { b[n++] = '0' + (int)(x % 10); x /= 10; } while (n) putchar(b[--n]); }
static u64 isqrt64(u64 n) { u64 r = (u64)sqrtl((long double)n); while (r * r > n) r--; while ((r + 1) * (r + 1) <= n) r++; return r; }
int main(int argc, char **argv) {
    u64 X2 = strtoull(argv[1], 0, 10), L = strtoull(argv[2], 0, 10);
    int bal = argc > 3 && !strcmp(argv[3], "bal");
    u64 sq = isqrt64(L) + 1, i, j;
    char *bs = calloc(sq + 1, 1); u64 *bp = malloc(sizeof(u64) * (sq + 1)); u64 nbp = 0;
    for (i = 2; i <= sq; i++) if (!bs[i]) { bp[nbp++] = i; for (j = i * i; j <= sq; j += i) bs[j] = 1; }
    const u64 SEG = 1ull << 24; char *seg = malloc(SEG);
    u64 n = 0; /* number of primes processed so far */
    pre[0] = 0; u128 D = 0; u64 nump = 0, next_ck = 10; while (next_ck <= X2) next_ck *= 10;
    u64 lowest = ~(u64)0;
    for (u64 lo = 0; lo <= L; lo += SEG) {
        u64 hi = lo + SEG; if (hi > L + 1) hi = L + 1;
        memset(seg, 0, hi - lo);
        if (lo == 0) { seg[0] = seg[1] = 1; }
        for (u64 a = 0; a < nbp; a++) { u64 q = bp[a]; if (q * q >= hi) break;
            u64 st = q * q; if (st < lo) st = ((lo + q - 1) / q) * q;
            for (u64 x = st; x < hi; x += q) seg[x - lo] = 1; }
        for (u64 x = lo; x < hi; x++) if (!seg[x - lo]) {
            u64 p = x;
            if (p > X2) {
                while (p > next_ck) { printf("partial (%lu,%lu]: primes=%lu D=", X2, next_ck, nump); pr128(D); printf(" bound=%.9e\n", (double)D / 79228162514264337593543950336.0); fflush(stdout); next_ck *= 10; }
                u64 K;
                if (!bal) K = isqrt64(4 * p - 3) + 1;
                else { K = isqrt64(2 * p); while (K * (K + 1) < 2 * p) K++; while (K > 1 && (K - 1) * K >= 2 * p) K--; }
                if (K >= RB || K > n) { fprintf(stderr, "window problem at %lu\n", p); return 2; }
                u128 C = pre[n % RB] - pre[(n - K) % RB];
                u64 lw = pr[(n - K) % RB]; if (lw < lowest) lowest = lw;
                if (bal && 2 * lw <= p) { fprintf(stderr, "window below p/2 at %lu\n", p); return 4; }
                D += ((C << 32) + p - 1) / p; nump++;
            }
            u128 c = (((u128)1) << 64) / p + (((((u128)1) << 64) % p) ? 1 : 0);
            pr[n % RB] = p; pre[(n + 1) % RB] = pre[n % RB] + c; n++;
        }
    }
    printf("RESULT%s (%lu,%lu]: primes=%lu lowest_window_prime=%lu D=", bal ? "_BAL" : "_EH", X2, L, nump, lowest); pr128(D);
    printf(" bound=D/2^96=%.9e\n", (double)D / 79228162514264337593543950336.0);
    if (lowest <= 100000) printf("WARNING: window reaches 1e5\n");
    return 0;
}
