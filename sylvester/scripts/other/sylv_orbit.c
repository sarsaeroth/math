/* For each odd prime p < LIM: iterate s_1 = 2, s_{k+1} = s_k^2 - s_k + 1 modulo p^2.
 * Report primes p dividing some s_m (the set S), the index m, t_p = (s_m/p) mod p,
 * and whether 2 s_k - 1 = 0 mod p for some k < m (then j = m - k).
 * Orbit mod p is eventually periodic; we stop at the first repeat (Floyd-free: step bound 4p).
 * Exact 128-bit arithmetic.  Usage: ./sylv_orbit LIM > out
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128;
int main(int argc, char **argv) {
    long LIM = atol(argv[1]);
    char *comp = calloc(LIM + 1, 1);
    for (long i = 2; i * i <= LIM; i++) if (!comp[i]) for (long j = i * i; j <= LIM; j += i) comp[j] = 1;
    unsigned char *seen = malloc(LIM + 1);
    for (long p = 3; p <= LIM; p++) {
        if (comp[p]) continue;
        uint64_t P2 = (uint64_t)p * p;
        memset(seen, 0, p);
        uint64_t s = 2;          /* s_k mod p^2 */
        long k = 1, khalf = -1;
        uint64_t half = (p + 1) / 2; /* 1/2 mod p */
        while (1) {
            uint64_t r = s % p;
            if (r == 0) {
                uint64_t t = (s / p) % p;
                printf("%ld %ld %lu %ld\n", p, k, (unsigned long)t, khalf);
                break;
            }
            if (seen[r]) break;
            seen[r] = 1;
            if (r == half && khalf < 0) khalf = k;
            s = (uint64_t)(((u128)s * s + P2 - s + 1) % P2);
            k++;
        }
    }
    return 0;
}
