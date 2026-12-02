# ed_canon.py -- test the predicted description of the coincidence classes of F(e,d,G) (x) U_m.
# Prediction (README, 2026-12-01 section): (e,m,G) is "canonical" (no move available) iff for every prime q | m:
#   q odd: q | e and r !== 1 mod q  (i.e. G_q(1) = 1);
#   q = 2: 4 | e, r == 3 mod 4 (G_2(1) = 2, G_2(d) >= 4) and NOT (2^2 || e and ord_4 type k=1, i.e. the D8 type).
# Then #distinct F = #canonical tuples, and every F-class contains exactly one canonical tuple.
import sys
from collections import defaultdict
from sympy import factorint, divisors
from converse4 import Gfuncs, fraction
N = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
byF = defaultdict(list)
for e in range(1, N + 1):
    gens = [(1, (1,))] if e == 1 else list(Gfuncs(e, N))
    fe = factorint(e)
    for d, G in gens:
        F0 = fraction(e, d, G); Ds = divisors(d)
        G1 = G[0]
        for m in range(1, N // (e * d) + 1):
            canon = True
            for q in factorint(m):
                a = fe.get(q, 0)
                qa = q ** a
                g1q = G1 % (q ** (a + 1)) and __import__('math').gcd(G1, qa)
                if q != 2:
                    if not (a >= 1 and g1q == 1): canon = False
                else:
                    # minus type: a>=2 and G_2(1) = 2; D8 type: a==2 (then k=1 automatically)
                    if not (a >= 3 and g1q == 2): canon = False
            byF[tuple((D * m, c * m) for D, c in F0)].append(canon)
bad = sum(1 for v in byF.values() if sum(v) != 1)
print("N =", N, "distinct F:", len(byF), " F-classes without exactly one canonical tuple:", bad)
