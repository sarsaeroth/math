# ed_check.py -- does the tame fraction F determine e, d (and m = f/d)?
# For every admissible (e, d, G) (converse4.Gfuncs) and m >= 1 with e*d*m <= N, form F(e,d,G) (x) U_m and check:
#  (1) [P in README] d = (smallest denominator) / (multiplicity of the largest denominator);
#  (2) [V] F determines the function H = m*G on divisors of d (hence the class-size data), i.e. distinct
#      (e,m,G) with the same F all have the same m*G;
#  (3) count/list the coincidence classes with more than one (e,m).
# Usage: python3 ed_check.py N
import sys
from collections import defaultdict
from converse4 import Gfuncs, fraction

N = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
byF = defaultdict(set)
bad1 = 0; tot = 0
for e in range(1, N + 1):
    gens = [(1, (1,))] if e == 1 else list(Gfuncs(e, N))
    for d, G in gens:
        F0 = fraction(e, d, G)
        for m in range(1, N // (e * d) + 1):
            F = tuple((D * m, c * m) for D, c in F0)
            tot += 1
            n = F[-1][0]; z = F[-1][1]; cmin = F[0][0]
            assert n == e * d * m
            if cmin % z or cmin // z != d: bad1 += 1
            byF[F].add((e, d, m, G))
print("N =", N, "cases (e,d,G,m):", tot, " failures of d = cmin/|Z|:", bad1)
badH = 0; multi = 0; ex = []
for F, S in byF.items():
    if len(S) > 1:
        multi += 1
        Hs = {(d, tuple(m * g for g in G)) for e, d, m, G in S}
        if len(Hs) > 1: badH += 1
        if len(ex) < 12: ex.append(sorted((e, d, m) for e, d, m, G in S))
print("distinct F:", len(byF), " F with >1 (e,d,m,G):", multi, " F with >1 H=m*G:", badH)
print("m=1 only: F with >1 (e,d,G):", sum(1 for S in byF.values() if len({s for s in S if s[2] == 1}) > 1))
for x in ex: print("  ", x)
