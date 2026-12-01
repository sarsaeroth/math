// Rigorous refutation of t-LC counterexamples among additive Mahler series
//   Theta(t) = Theta(t^b) + A(t)/B(t),  Theta = sum_{n>=1} a_n t^{-n},  deg A < deg B,
// over F_q (q prime <= 13, or q = 4, 8, 16).
//
// Dichotomy (Badziahin 2020 Prop. 2, additive form): with K = |A1||B||B|_t, here A1 = B,
// if some shift {t^m Theta} has a partial quotient of degree > D0 = (2 deg B - v_t(B))/(b-1)
// then t-LC holds for Theta.  A BM jump of height h is a PQ of degree h; a pending value
// k+1-2L > D0 forces the next PQ above D0 or rationality.  Either certifies t-LC.
//
// usage: mahler q b dmin dmax N [maxprint]      enumerate all monic B, all A (coprime), report survivors
//        mahler q b 0 0 N  B_coeffs... / A_coeffs...   (single series; coeffs low-to-high)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int Q, ADD[64][64], MUL[64][64], NEG[64], INV[64];

static void field(int q) {
    Q = q;
    int prime = 1; for (int i = 2; i < q; i++) if (q % i == 0) prime = 0;
    if (prime) {
        for (int a = 0; a < q; a++) for (int b = 0; b < q; b++) { ADD[a][b] = (a + b) % q; MUL[a][b] = a * b % q; }
    } else {
        int poly = q == 4 ? 0x7 : q == 8 ? 0xB : q == 16 ? 0x13 : q == 32 ? 0x25 : 0x43, deg = q == 4 ? 2 : q == 8 ? 3 : q == 16 ? 4 : q == 32 ? 5 : 6;
        for (int a = 0; a < q; a++) for (int b = 0; b < q; b++) {
            ADD[a][b] = a ^ b;
            int r = 0, x = a, y = b;
            while (y) { if (y & 1) r ^= x; y >>= 1; x <<= 1; if (x >> deg & 1) x ^= poly; }
            MUL[a][b] = r;
        }
    }
    for (int a = 0; a < q; a++) for (int b = 0; b < q; b++) { if (ADD[a][b] == 0) NEG[a] = b; if (MUL[a][b] == 1) INV[a] = b; }
}

// polynomial gcd degree (coeff arrays low-to-high)
static int pdeg(const int *p, int n) { while (n >= 0 && p[n] == 0) n--; return n; }
static int gcd_deg(const int *a0, int da, const int *b0, int db) {
    int a[64], b[64];
    memcpy(a, a0, sizeof(int) * (da + 1)); memcpy(b, b0, sizeof(int) * (db + 1));
    da = pdeg(a, da); db = pdeg(b, db);
    while (db >= 0) {
        while (da >= db) {
            int c = MUL[a[da]][INV[b[db]]], s = da - db;
            for (int i = 0; i <= db; i++) a[i + s] = ADD[a[i + s]][NEG[MUL[c][b[i]]]];
            da = pdeg(a, da);
        }
        int t[64]; memcpy(t, a, sizeof t); memcpy(a, b, sizeof t); memcpy(b, t, sizeof t);
        int td = da; da = db; db = td;
    }
    return da;
}

static int N;
static unsigned char *w, *Cp, *Bp;  // w: coefficients; Cp/Bp: per-shift BM polys (N each)
static int *L, *M, *Bd;

// coefficients r_n (n=1..N) of A/B in t^{-1}
static void series(const int *A, int dA, const int *B, int dB, int b) {
    // A/B = sum r_n t^{-n}: r satisfies sum_i B_i r_{n+i-dB}... solve via B * R = A
    // write R = sum_{n>=1} r_n t^{-n}; coefficient of t^{k} in B*R for k <= dB-1: sum_i B_i r_{i-k} = A_k
    static int r[1 << 16];
    int lead = INV[B[dB]];
    for (int n = 1; n <= N; n++) {
        int k = dB - n;   // match coefficient of t^k
        int s = (k >= 0 && k <= dA) ? A[k] : 0;
        for (int i = 0; i < dB; i++) { int m = i - k; if (m >= 1 && m < n) s = ADD[s][NEG[MUL[B[i]][r[m]]]]; }
        r[n] = MUL[s][lead];
    }
    for (int n = 1; n <= N; n++) { int v = r[n]; if (n % b == 0) v = ADD[v][w[n / b - 1]]; w[n - 1] = v; }
}

// returns depth at which a certificate (PQ or pending > D0) is found, or -1 (survivor up to N);
// *maxpq = largest completed PQ seen
static int run(int D0, int *maxpq, int *where) {
    int mx = 0;
    for (int d = 0; d < N; d++) {
        unsigned char *C = Cp + (size_t)d * N, *Bq = Bp + (size_t)d * N;
        memset(C, 0, N); memset(Bq, 0, N); C[0] = 1; Bq[0] = 1; L[d] = 0; M[d] = 1; Bd[d] = 1;
        for (int s = 0; s <= d; s++) {
            C = Cp + (size_t)s * N; Bq = Bp + (size_t)s * N;
            int j = d - s, disc = 0;
            for (int i = 0; i <= L[s]; i++) disc = ADD[disc][MUL[C[i]][w[d - i]]];
            if (disc) {
                int coef = NEG[MUL[disc][INV[Bd[s]]]], m = M[s];
                if (2 * L[s] <= j) {
                    int h = j + 1 - 2 * L[s];
                    if (h > mx) mx = h;
                    if (h > D0) { *maxpq = mx; *where = s; return d + 1; }
                    static unsigned char T[1 << 16];
                    int len = L[s] + 1; memcpy(T, C, len > N ? N : len);
                    for (int i = 0; i + m < N && i <= j; i++) if (Bq[i]) C[i + m] = ADD[C[i + m]][MUL[coef][Bq[i]]];
                    memset(Bq, 0, N); memcpy(Bq, T, len > N ? N : len);
                    L[s] = j + 1 - L[s]; M[s] = 1; Bd[s] = disc;
                } else {
                    for (int i = 0; i + m < N && i <= j; i++) if (Bq[i]) C[i + m] = ADD[C[i + m]][MUL[coef][Bq[i]]];
                    M[s]++;
                }
            } else M[s]++;
            if (j + 2 - 2 * L[s] > D0) { *maxpq = mx; *where = s; return d + 1; }
        }
    }
    *maxpq = mx; *where = -1; return -1;
}

int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "usage\n"); return 1; }
    field(atoi(argv[1]));
    int b = atoi(argv[2]), dmin = atoi(argv[3]), dmax = atoi(argv[4]); N = atoi(argv[5]);
    int maxprint = argc > 6 && dmin > 0 ? atoi(argv[6]) : 20;
    w = calloc(N, 1); Cp = calloc((size_t)N * N, 1); Bp = calloc((size_t)N * N, 1);
    L = calloc(N, sizeof(int)); M = calloc(N, sizeof(int)); Bd = calloc(N, sizeof(int));
    if (dmin == 0) {  // single series: B coeffs then "/" then A coeffs
        int A[64] = {0}, B[64] = {0}, dA = -1, dB = -1, i = 6;
        for (; i < argc && strcmp(argv[i], "/"); i++) B[++dB] = atoi(argv[i]) % Q;
        for (i++; i < argc; i++) A[++dA] = atoi(argv[i]) % Q;
        dB = pdeg(B, dB); dA = pdeg(A, dA);
        int v = 0; while (B[v] == 0) v++;
        int g = gcd_deg(A, dA, B, dB);
        int D0 = (2 * dB - v) / (b - 1), mp, wh;
        if (getenv("D0OVR")) D0 = atoi(getenv("D0OVR"));
        series(A, dA, B, dB, b);
        if (getenv("DUMP")) { for (int k = 0; k < N; k++) putchar('0' + w[k]); putchar('\n'); }
        int r = run(D0, &mp, &wh);
        printf("q=%d b=%d degB=%d v=%d gcddeg=%d D0=%d : %s depth=%d shift=%d maxPQ=%d\n", Q, b, dB, v, g, D0,
               r > 0 ? "REFUTED" : "survives", r, wh, mp);
        return 0;
    }
    for (int d = dmin; d <= dmax; d++) {
        long total = 0, refuted = 0, surv = 0, nB = 1, nA = 1; int hist[1 << 12] = {0}, printed = 0, worst = 0;
        for (int i = 0; i < d; i++) { nB *= Q; nA *= Q; }
        for (long ib = 0; ib < nB; ib++) {
            int B[64], dB = d; long x = ib;
            for (int i = 0; i < d; i++) { B[i] = x % Q; x /= Q; } B[d] = 1;
            int v = 0; while (B[v] == 0) v++;
            int D0 = (2 * d - v) / (b - 1);
            for (long ia = 1; ia < nA; ia++) {
                int A[64], dA; long y = ia;
                for (int i = 0; i < d; i++) { A[i] = y % Q; y /= Q; }
                dA = pdeg(A, d - 1);
                if (gcd_deg(A, dA, B, dB) > 0) continue;
                total++;
                series(A, dA, B, dB, b);
                int mp, wh, r = run(D0, &mp, &wh);
                if (r > 0) { refuted++; if (r < (1 << 12)) hist[r]++; if (r > worst) worst = r; }
                else {
                    surv++;
                    if (printed < maxprint) {
                        printed++;
                        printf("  survivor d=%d D0=%d maxPQ=%d  B=", d, D0, mp);
                        for (int i = 0; i <= dB; i++) printf("%d ", B[i]);
                        printf("/ A="); for (int i = 0; i <= d - 1; i++) printf("%d ", A[i]); printf("\n");
                    }
                }
            }
        }
        printf("q=%d b=%d d=%d N=%d : coprime pairs %ld, refuted %ld, survivors %ld, max certificate depth %d\n",
               Q, b, d, N, total, refuted, surv, worst);
        fflush(stdout);
    }
    return 0;
}
