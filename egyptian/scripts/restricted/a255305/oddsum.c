/* Subset sums of distinct items (ascending list from a file) as a bitset on [0,L].
   Prints b = largest non-representable <= L, and a certificate that everything > b is
   representable: at some stage n (items x_1..x_n processed), with g_n = last zero <= L,
   L - g_n >= x_{n+1}; then R_n contains [g_n+1, L] and the interval-extension lemma
   (plus x_{m} <= 1.2 x_{m-1}) gives all integers > g_n.  Optionally dumps the bitset.
   Stops once certified and the next item exceeds the current last zero
   (later items cannot change positions <= g).
   usage: oddsum items.txt L [dump.bin]                                              */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>
typedef uint64_t u64;
static long long lastzero(u64 *a, long long L, long long from) {
    for (long long p = from; p >= 0; p--) {           /* from: upper bound, scan down */
        if ((p & 63) == 63 && p >= 63 && a[p >> 6] == ~0ULL) { p -= 63; continue; }
        if (!((a[p >> 6] >> (p & 63)) & 1)) return p;
    }
    return -1;
}
int main(int argc, char **argv) {
    FILE *f = fopen(argv[1], "r"); long long L = atoll(argv[2]);
    long long cap = 1 << 20, n = 0; long long *it = malloc(cap * sizeof *it);
    long long x;
    while (fscanf(f, "%lld", &x) == 1) { if (n == cap) { cap *= 2; it = realloc(it, cap * sizeof *it);} it[n++] = x; }
    fclose(f);
    long long W = L / 64 + 1;
    u64 *a = calloc(W, sizeof(u64)); a[0] = 1;
    long long g = L, cert_n = -1, cert_g = -1;
    for (long long m = 0; m < n && it[m] <= L; m++) {
        long long xx = it[m], q = xx >> 6; int r = xx & 63;
        long long Wg = (g >> 6) + 1;   /* words above the last zero are already all ones */
        if (Wg > W) Wg = W;
        if (q >= 8192) {
            for (long long hi = Wg; hi > q; hi -= q) {      /* round: [lo,hi) reads [lo-q-1,hi-q) */
                long long lo = hi - q; if (lo < q) lo = q;
                #pragma omp parallel for schedule(static)
                for (long long i = lo; i < hi; i++) {
                    u64 v = r ? (a[i - q] << r) | (i - q - 1 >= 0 ? a[i - q - 1] >> (64 - r) : 0) : a[i - q];
                    a[i] |= v;
                }
                if (lo == q) break;
            }
        } else {
            for (long long i = Wg - 1; i >= q; i--) {
                u64 v = r ? (a[i - q] << r) | (i - q - 1 >= 0 ? a[i - q - 1] >> (64 - r) : 0) : a[i - q];
                a[i] |= v;
            }
        }
        g = lastzero(a, L, g);
        if (cert_n < 0 && m + 1 < n && L - g >= it[m + 1]) { cert_n = m + 1; cert_g = g;
            fprintf(stderr, "certified after %lld items (x_n=%lld): last zero %lld, next item %lld\n", m + 1, xx, g, it[m + 1]); }
        if (cert_n >= 0 && m + 1 < n && it[m + 1] > g) { fprintf(stderr, "stop: next item %lld > last zero %lld\n", it[m+1], g); break; }
        if ((m & 1023) == 0) fprintf(stderr, "item %lld x=%lld lastzero=%lld\n", m, xx, g);
    }
    printf("L=%lld items=%lld b=%lld certified=%s cert_n=%lld cert_g=%lld\n", L, n, g, cert_n >= 0 ? "yes" : "NO", cert_n, cert_g);
    if (argc > 3) { FILE *o = fopen(argv[3], "wb"); fwrite(a, sizeof(u64), W, o); fclose(o); }
    return 0;
}
