"""Compare brute-force counts of (E, C) over F_p (hecke_count_out.txt) with
 (a) per trace t:  sum_{E/F_p, tr t} c_N(E)/|Aut E| = (1/2) W(t) = (1/2) sum_f h_w((t^2-4p)/f^2) mu(t,f,p;N)
 (b) mass formula: sum_{(E,C)/F_p} 1/|Aut(E,C)| = p + 1 - C_p(N) - tr(T_p | S_2(Gamma0(N)))   [C_p = # F_p-rational cusps]
     and #X0(N)(F_p) = p + 1 - tr T_p = mass + C_p
 (c) level-N Birch moments: sum_{(E,C)} P_k(t)/|Aut| = -C_p - tr(T_p|S_k(Gamma0(N))), k = 4, 6, P_4 = t^2-p, P_6 = t^4-3pt^2+p^2
 using traces from modular symbols (hecke_count_ms_out.txt)."""
from hecke_lib import *
from collections import defaultdict
from sympy import factorint
MS = [2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25]
rows = []
for line in open('hecke_count_out.txt'):
    v = list(map(int, line.split()))
    p, a, b, t, aut = v[:5]; rows.append((p, t, aut, dict(zip(MS, v[5:]))))
ms = {}
for line in open('hecke_count_ms_out.txt'):
    N, k, p, tr = map(int, line.split()); ms[(N, k, p)] = tr
def Cp(N, p): return sum(int(totient(gcd(d, N // d))) for d in divisors(N) if (p - 1) % gcd(d, N // d) == 0)
def cN(c, N):
    r = 1
    for l, e in factorint(N).items():
        if l ** e not in c: return None
        r *= c[l ** e]
    return r
primes = sorted(set(r[0] for r in rows))
badt = badm = badk = tot = 0
summary = []
for N in range(1, 26):
    if cN(rows[0][3], N) is None: continue
    for p in primes:
        if N % p == 0: continue
        pt = defaultdict(F); mass = F(0); mom = {4: F(0), 6: F(0)}; massE = F(0)
        for (q, t, aut, c) in rows:
            if q != p: continue
            w = F(cN(c, N), aut); pt[t] += w; mass += w; massE += F(1, aut)
            for k in (4, 6): mom[k] += Pk(t, p, k) * w
        assert massE == p
        for t in range(-isqrt(4 * p), isqrt(4 * p) + 1):
            tot += 1
            if pt[t] != elliptic_weight(t, p, N) / 2: badt += 1; print("per-t mismatch", N, p, t, pt[t], elliptic_weight(t, p, N) / 2)
        if (N, 2, p) in ms:
            if mass != p + 1 - Cp(N, p) - ms[(N, 2, p)]: badm += 1; print("mass mismatch", N, p, mass)
            for k in (4, 6):
                if mom[k] != -Cp(N, p) - ms[(N, k, p)]: badk += 1; print("moment mismatch", N, k, p, mom[k])
            if p in (5, 7, 11, 13, 61) and N in (11, 13, 14, 15, 23, 25):
                summary.append(f"N={N} p={p}: mass={mass}, C_p={Cp(N,p)}, tr T_p={ms[(N,2,p)]}, #X0(N)(F_p)={mass+Cp(N,p)}")
print(f"(a) per-t: {tot} (N,p,t) cases, {badt} mismatches")
print(f"(b) mass formula: mismatches {badm};  (c) k=4,6 moments: mismatches {badk}")
print("N values:", [N for N in range(1, 26) if cN(rows[0][3], N) is not None], " primes:", primes)
print("\n".join(summary))
