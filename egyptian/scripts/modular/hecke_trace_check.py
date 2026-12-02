"""Check Cohen's trace formula against modular symbols (hecke_ms_out.txt), N<=50, n<=30, k=2,4,6;
and the n=1, k=2 term-by-term identification with Brown's class equation of Gamma0(N)."""
from hecke_lib import *
ms = {}
for line in open('hecke_ms_out.txt'):
    p = line.split()
    if len(p) == 4 and p[0].isdigit(): ms[tuple(map(int, p[:3]))] = int(p[3])
bad = 0; cnt = 0
for (N, k, n), v in sorted(ms.items()):
    tr = trace(n, N, k); cnt += 1
    if tr != v: bad += 1; print("MISMATCH", N, k, n, tr, v)
print(f"trace formula vs modular symbols: {cnt} cases, {bad} mismatches")
# n = 1, k = 2: term by term
bad = 0
for N in range(1, 1001):
    a1, a2, a3, a4 = A1(1, N, 2), A2(1, N, 2, per_t=True), A3(1, N, 2), A4(1, N, 2)
    ok = (a1 == F(psi(N), 12) and a2[0] == -F(eps2(N), 4) and a2[1] == a2[-1] == -F(eps3(N), 6)
          and a3 == -F(cusps(N), 2) and a4 == 1 and a1 + sum(a2.values()) + a3 + a4 == genus(N))
    # -2*(trace formula) = Brown: 2-2g-c = -mu/6 + e2/2 + 2 e3/3
    lhs = 2 - 2 * genus(N) - cusps(N); rhs = -F(psi(N), 6) + F(eps2(N), 2) + F(2 * eps3(N), 3)
    if not ok or lhs != rhs: bad += 1; print("n=1 mismatch", N)
print("n=1,k=2 term-by-term (A1=mu/12, A2_t=0 = -e2/4, A2_t=+-1 = -e3/6 each, A3=-c/2, A4=1), N<=1000: mismatches", bad)
