// Exact min of D(x) = ||R x||^2 over x in {+-1}^n (R: m x n upper trapezoidal, columns already permuted),
// i.e. D(C) = min ||P_- x||^2 for a Paley matrix. Depth-first branch and bound ("sphere decoding"):
// levels assign columns n-1, n-2, ..., 0. Row i is complete once column i is assigned.
// Lower bound at a node: completed rows + sum_i max(0, |p_i| - s_i)^2 (box bound per orthogonal row).
// x_{n-1} = +1 fixed (global sign). Reports min and all x within tol of the min (enumerated with
// bound = incumbent + tol). Usage: sd <Rfile> <initial_bound> <split_levels> [solfile]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <omp.h>
#define MAXN 160
#define MAXM 80
static int n, m;
static double R[MAXM][MAXN];
static double S[MAXN + 1][MAXM];   // S[l][i] = sum_{j < l} |R_ij|  (unassigned columns when columns < l are free)
static double bound; static const double TOL = 1e-7;
static long long nsol = 0; static double gbest = 1e300; static int bestx[MAXN];
static FILE *solf = NULL; static int countmode = 0;
static long long totnodes = 0;
typedef struct { double p[MAXM]; double done; int x[MAXN]; long long nodes; } st_t;
static void report(st_t *s) {
    double D = s->done;
    #pragma omp critical
    {
        if (countmode) { if (D < gbest) { gbest = D; memcpy(bestx, s->x, sizeof(int) * n); } nsol++;
            if (solf) fprintf(solf, "%.12f\n", D); }
        else {
        if (D < gbest - TOL) { gbest = D; nsol = 0; memcpy(bestx, s->x, sizeof(int) * n);
            if (D + TOL < bound) bound = D + TOL; }
        if (D <= gbest + TOL) { nsol++; if (solf) { fprintf(solf, "%.12f", D); for (int j = 0; j < n; j++) fprintf(solf, " %d", s->x[j]); fprintf(solf, "\n"); } }
        }
    }
}
// assign column l-1 (columns >= l already assigned)
static void dfs(st_t *s, int l) {
    s->nodes++;
    if (l == 0) { report(s); return; }
    int j = l - 1;
    for (int v = 1; v >= -1; v -= 2) {
        // apply
        int lim = (j < m) ? j + 1 : m;  // rows 0..lim-1 have column j (rows i <= j)
        double newdone = s->done;
        if (j < m) { double t = s->p[j] + R[j][j] * v; newdone += t * t; }
        double b = *(volatile double *)&bound;
        if (newdone > b) continue;
        double lb = newdone; int ok = 1;
        int rows = (j < m) ? j : m;
        for (int i = 0; i < rows; i++) {
            double t = fabs(s->p[i] + R[i][j] * v) - S[j][i];
            if (t > 0) { lb += t * t; if (lb > b) { ok = 0; break; } }
        }
        if (!ok) continue;
        double save = s->done;
        for (int i = 0; i < lim; i++) s->p[i] += R[i][j] * v;
        s->done = newdone; s->x[j] = v;
        dfs(s, l - 1);
        for (int i = 0; i < lim; i++) s->p[i] -= R[i][j] * v;
        s->done = save;
    }
}
int main(int argc, char **argv) {
    FILE *f = fopen(argv[1], "r");
    if (fscanf(f, "%d %d", &n, &m) != 2) return 1;
    for (int i = 0; i < m; i++) for (int j = 0; j < n; j++) if (fscanf(f, "%lf", &R[i][j]) != 1) return 1;
    fclose(f);
    bound = atof(argv[2]) + TOL;
    int T = atoi(argv[3]); if (T > n - m - 1) T = n - m - 1;
    if (argc > 4) solf = fopen(argv[4], "w");
    if (getenv("COUNT")) countmode = 1;  // count/list ALL x with D <= bound (bound fixed)
    for (int i = 0; i < m; i++) S[0][i] = 0;
    for (int l = 1; l <= n; l++) for (int i = 0; i < m; i++) S[l][i] = S[l - 1][i] + ((l - 1 >= i) ? fabs(R[i][l - 1]) : 0);
    // prefixes: column n-1 = +1, columns n-2 .. n-1-T enumerated (T <= free columns)
    long long NP = 1LL << T;
    #pragma omp parallel for schedule(dynamic, 1) reduction(+:totnodes)
    for (long long pre = 0; pre < NP; pre++) {
        st_t s; memset(&s, 0, sizeof s);
        s.x[n - 1] = 1; for (int i = 0; i < m; i++) s.p[i] = R[i][n - 1];
        for (int t = 0; t < T; t++) { int j = n - 2 - t; int v = ((pre >> t) & 1) ? -1 : 1; s.x[j] = v; for (int i = 0; i < m; i++) s.p[i] += R[i][j] * v; }
        // prefix lower bound
        double lb = 0; for (int i = 0; i < m; i++) { double t = fabs(s.p[i]) - S[n - 1 - T][i]; if (t > 0) lb += t * t; }
        if (lb <= bound) dfs(&s, n - 1 - T);
        totnodes += s.nodes;
    }
    printf("n=%d m=%d min D=%.12f  #optimal x (x_last=+1 fixed)=%lld  nodes=%lld\n", n, m, gbest, nsol, totnodes);
    printf("x:"); for (int j = 0; j < n; j++) printf(" %d", bestx[j]); printf("\n");
    if (solf) fclose(solf);
    return 0;
}
