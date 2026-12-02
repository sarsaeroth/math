"""Worked examples for hecke.md: Egyptian breakdowns and asymptotics."""
from hecke_lib import *
from collections import defaultdict
from sympy import divisor_sigma, primerange
MS = [2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25]
rows = [list(map(int, l.split())) for l in open('hecke_count_out.txt')]
def show(N, p):
    print(f"--- (E,C)/F_{p}, N={N}: terms c_N(E)/|Aut E| grouped by t;  (1/2)W(t) from trace formula")
    l = MS.index(N); tot = F(0); byt = defaultdict(list)
    for r in rows:
        if r[0] != p or r[5 + l] == 0: continue
        byt[r[3]].append(F(r[5 + l], r[4]))
    for t in sorted(byt):
        s = sum(byt[t]); tot += s
        print(f"  t={t:+d}: " + " + ".join(str(x) for x in byt[t]) + f" = {s}   (W/2 = {elliptic_weight(t,p,N)/2})")
    print("  total mass =", tot)
show(11, 5); show(4, 7); show(9, 13)
print("\n--- level-N Kronecker-Hurwitz: sum_{t^2<4n} W(t;N) = 2A1 + 2A3 + 2A4 - 2 tr(T_n|S_2(Gamma0(N)))   [Lefschetz for T_n on X0(N)]")
for N in (1, 11, 37):
    for n in (1, 2, 3, 4, 6, 9):
        lhs = sum(elliptic_weight(t, n, N) for t in range(-isqrt(4*n-1), isqrt(4*n-1)+1))
        print(f"  N={N} n={n}: sum_t W = {lhs},  2A1={2*A1(n,N,2)}, 2A3={2*A3(n,N,2)}, 2A4={2*A4(n,N,2)}, -2tr={-2*trace(n,N,2)}")
print("\n--- asymptotics: sum_t W(t;N) / 2 sigma(n) for gcd(n,N)=1 (main term independent of N)")
for N in (11, 23, 35):
    out = []
    for n in (101, 401, 1009, 2003, 4001):
        if gcd(n, N) != 1: continue
        lhs = sum(elliptic_weight(t, n, N) for t in range(-isqrt(4*n-1), isqrt(4*n-1)+1))
        out.append(f"n={n}: {float(lhs/(2*divisor_sigma(n))):.4f}")
    print(f"  N={N}: " + ", ".join(out))
