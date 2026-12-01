"""Claim F4: over F_q with q = p^m, 6 | m (or q = 8 when p = 2), M = T^(p^2) - T^p + T splits into p^2 distinct
monic linear factors P, and for every P | M:  P | M/P - 1  (polynomial Giuga)  and  P - 1 | M - 1  (Carlitz-Korselt).
Also check it FAILS (does not split) over F_{p^m} for m not divisible by 6 (resp. 3), m <= 6."""
import sys, cypari2
gp = cypari2.Pari(); gp.allocatemem(10**9)
def check(p, m):
    g = gp.ffgen(gp('%d^%d' % (p, m)), 'a')
    T = gp('T')
    M = (T**(p*p) - T**p + T) * gp.ffgen(gp('%d^%d' % (p, m)), 'a')**0
    fa = gp.factor(M)
    Ps = [fa[0][i] for i in range(len(fa[0]))]
    split = all(gp.poldegree(P) == 1 for P in Ps) and len(Ps) == p*p
    if not split: return "does not split (factor degrees %s)" % sorted(int(gp.poldegree(P)) for P in Ps)
    giuga = all(gp.Mod(M/P - 1, P) == 0 for P in Ps)
    kors = all(gp.Mod(M - 1, P - 1) == 0 for P in Ps)
    D = sum(M/P for P in Ps)
    return "splits into %d linear factors; Giuga %s; Carlitz-Korselt %s; sum M/P = %s" % (len(Ps), giuga, kors, D)
for p, ms in [(2, [1, 2, 3, 6]), (3, [1, 2, 3, 6]), (5, [1, 2, 3, 6]), (7, [6])]:
    for m in ms:
        print("p=%d m=%d:" % (p, m), check(p, m), flush=True)
