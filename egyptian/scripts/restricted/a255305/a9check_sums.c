/* a9check_sums.c -- independent computation of the largest integer that is NOT a sum of
   distinct elements of a given item set (ascending list in a file).  Written from scratch;
   it shares no code with oddsum.c.

   Algorithm ("mirror window"):
     R_n = set of subset sums of the first n items x_1 < ... < x_n,  S_n = x_1 + ... + x_n.
     R_n is symmetric: s in R_n  <=>  S_n - s in R_n.
     We keep the bitset of R_n on [0, C] only.
   Phase 1 (while S_n <= 2C): R_n is known on all of [0, S_n] by the mirror. Let c_n be the
     largest zero of R_n in [0, S_n/2]; then R_n contains the run [c_n+1, S_n-c_n-1].
     As soon as S_n - 2c_n - 1 >= x_{n+1} we stop phase 1 with c* = c_n.
     LEMMA: if R_n contains [c+1, S_n-c-1], S_n-2c-1 >= x_{n+1}, and x_{m+1} <= 2 x_m for all
     m > n, then every integer > c is a sum of distinct items.
     (Induction: R_{m+1} = R_m u (R_m + x_{m+1}) contains [c+1, S_{m+1}-c-1] because the two
     runs overlap/touch when x_{m+1} <= S_m-2c-1; and S_{m+1}-2c-1 >= 2x_{m+1} >= x_{m+2}.)
     The ratio hypothesis is checked by the caller (Bertrand), the program checks it on the list.
   Phase 2: process the remaining items in increasing order on [0, g] only, where g = current
     largest zero (<= c*); positions > c* are already known representable, and sources p-x
     of a target p <= g lie below g.  Stop when the next item exceeds g: then g is final.
   Output: b = g.  Optional dump of the final bitset words covering [0, b].
   Threads: pthreads, a target range is cut into rounds [lo,hi) with hi-lo <= q (q = x>>6), so
   all reads (words < lo) are untouched in that round; rounds go top-down.
   Alternative certificate (mode 'r', used for the big runs): after n items let c = largest zero
     of R_n in [0, C]; if C - c >= x_{n+1} then R_n contains [c+1, C], and by the same induction
     (R_{m} contains [c+1, C + x_{n+1} + ... + x_m], x_{m+1} <= 2 x_m) every integer > c is a sum.
   usage: a9check_sums items.txt C threads {m|r} [dump.bin]                                     */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <time.h>
typedef uint64_t W;
static W *A; static long long NW;            /* words 0..NW-1, bit p at A[p>>6] bit p&63 */
static int T;
static pthread_barrier_t bar;
static volatile long long g_lo, g_hi, g_q; static volatile int g_r, g_quit;
static int getbit(long long p) { return (A[p >> 6] >> (p & 63)) & 1; }
static void or_range(long long lo, long long hi, long long q, int r) {   /* words [lo,hi) */
    if (r == 0) { for (long long i = lo; i < hi; i++) A[i] |= A[i - q]; return; }
    long long i = lo;
    if (i == q) { A[i] |= A[0] << r; i++; }
    for (; i < hi; i++) A[i] |= (A[i - q] << r) | (A[i - q - 1] >> (64 - r));
}
static void *worker(void *arg) {
    long long t = (long long)arg;
    for (;;) {
        pthread_barrier_wait(&bar);
        if (g_quit) return NULL;
        long long len = g_hi - g_lo, a = g_lo + len * t / T, b = g_lo + len * (t + 1) / T;
        or_range(a, b, g_q, g_r);
        pthread_barrier_wait(&bar);
    }
}
/* R <- R u (R + x) on bit positions [x, top] */
static void add_item(long long x, long long top) {
    long long q = x >> 6; int r = x & 63;
    long long hiW = (top >> 6) + 1; if (hiW > NW) hiW = NW;
    if (hiW <= q) return;
    if (q < 65536 || T == 1) {                 /* sequential, descending (in place is safe) */
        for (long long i = hiW - 1; i >= q; i--) {
            W v = A[i - q] << r;
            if (r && i - q - 1 >= 0) v |= A[i - q - 1] >> (64 - r);
            if (r == 0) v = A[i - q];
            A[i] |= v;
        }
        return;
    }
    for (long long hi = hiW; hi > q; ) {
        long long lo = hi - q; if (lo < q) lo = q;
        g_lo = lo; g_hi = hi; g_q = q; g_r = r;
        pthread_barrier_wait(&bar);           /* start round (main thread is worker 0) */
        long long len = hi - lo; or_range(lo, lo + len / T, q, r);
        pthread_barrier_wait(&bar);           /* round done */
        hi = lo;
    }
}
static long long last_zero_le(long long p) {   /* largest zero position <= p, or -1 */
    while (p >= 0) {
        if ((p & 63) == 63 && A[p >> 6] == ~(W)0) { p -= 64; continue; }
        if (!getbit(p)) return p;
        p--;
    }
    return -1;
}
int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage\n"); return 1; }
    FILE *f = fopen(argv[1], "r"); long long C = atoll(argv[2]); T = atoi(argv[3]); char mode = argv[4][0];
    long long n = 0, cap = 1 << 16, v; long long *x = malloc(cap * sizeof *x);
    while (fscanf(f, "%lld", &v) == 1) { if (n == cap) { cap *= 2; x = realloc(x, cap * sizeof *x); } x[n++] = v; }
    fclose(f);
    for (long long i = 1; i < n; i++) if (x[i] <= x[i - 1]) { fprintf(stderr, "items not strictly ascending\n"); return 1; }
    NW = C / 64 + 1; A = calloc(NW, sizeof(W)); if (!A) { fprintf(stderr, "oom\n"); return 1; }
    A[0] = 1;
    pthread_barrier_init(&bar, NULL, T);
    pthread_t th[64]; for (long long t = 1; t < T; t++) pthread_create(&th[t], NULL, worker, (void *)t);
    time_t t0 = time(NULL);
    /* phase 1 */
    long long S = 0, m = 0, cstar = -1;
    if (mode == 'm') {                 /* mirror certificate */
        while (m < n) {
            if (S + x[m] > 2 * C) break;
            add_item(x[m], C); S += x[m]; m++;
            long long c = last_zero_le(S / 2);
            if (m < n && S - 2 * c - 1 >= x[m]) { cstar = c; break; }
        }
    } else {                           /* top-of-window run certificate */
        long long c = C;
        while (m < n && x[m] <= C) {
            add_item(x[m], C); S += x[m]; m++;
            c = last_zero_le(c);
            if (m < n && C - c >= x[m]) { cstar = c; break; }
        }
    }
    if (cstar < 0) { printf("FAIL: phase 1 not certified within C=%lld (n=%lld, S=%lld)\n", C, m, S); return 2; }
    fprintf(stderr, "phase1(%c): certified after %lld items, S=%lld, c*=%lld, next item %lld [%lds]\n",
            mode, m, S, cstar, x[m], (long)(time(NULL) - t0));
    /* ratio hypothesis x_{i+1} <= 2 x_i for i >= m (on the given list) */
    for (long long i = m; i + 1 < n; i++) if (x[i + 1] > 2 * x[i]) { printf("FAIL: ratio at %lld\n", x[i]); return 3; }
    /* phase 2 */
    long long g = cstar, m1 = m;
    while (m < n && x[m] <= g) {
        add_item(x[m], g); m++;
        g = last_zero_le(g);
        if ((m & 511) == 0) fprintf(stderr, "  item %lld x=%lld g=%lld [%lds]\n", m, x[m - 1], g, (long)(time(NULL) - t0));
    }
    if (m == n) { printf("FAIL: item list exhausted below g=%lld\n", g); return 4; }
    long long cnt = 0; for (long long w = 0; w < (g >> 6); w++) cnt += __builtin_popcountll(A[w]);
    for (long long p = (g >> 6) << 6; p <= g; p++) cnt += getbit(p);
    printf("mode=%c C=%lld items_in_file=%lld phase1_items=%lld c*=%lld phase2_items=%lld next_item=%lld b=%lld |R cap [0,b]|=%lld time=%lds\n",
           mode, C, n, m1, cstar, m - m1, x[m], g, cnt, (long)(time(NULL) - t0));
    if (argc > 5) { FILE *o = fopen(argv[5], "wb"); fwrite(A, sizeof(W), (g >> 6) + 1, o); fclose(o); }
    g_quit = 1; if (T > 1) pthread_barrier_wait(&bar);
    return 0;
}
