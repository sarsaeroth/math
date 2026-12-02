#!/usr/bin/env python3
"""
brown_sl2zp.py -- Brown's class equation for SL2(Z[1/p]) and PSL2(Z[1/p]), p prime.

Gamma = SL2(Z[1/p]) = A *_C B with A = SL2(Z), B = alpha^-1 SL2(Z) alpha, alpha = diag(p,1),
C = Gamma0(p) (Serre, Trees II.1.4). Gamma acts on the Bruhat-Tits tree T_p; a proper cocompact
contractible model is the 'tree of trees' (each vertex blown up to the Serre tree of SL2(Z)), so
Brown's theorem applies.

Class side.  Torsion classes of an amalgam = connected components of the *class graph*
(nodes = torsion classes of A and of B, edges = torsion classes of C joined to their images),
and chi(C_Gamma(x)) = sum_nodes chi(C_A(x_v)) - sum_edges chi(C_C(x_e))  (Bass-Serre for
C_Gamma(x) acting on the fixed subtree T_p^x).  Central classes +-1: centralizer Gamma,
chi(Gamma) = chi(A)+chi(B)-chi(C) = -1/6 + (p+1)/12 = (p-1)/12.
Non-central torsion of SL2(Z): classes S^{+-1} (ord 4, C = C4), R^{+-1} (ord 6, C = C6),
R^{+-2} (ord 3, C = C6), distinguished by trace and by sign of the lower-left entry c
(sign(c) is an SL2(R)-conjugacy invariant of elliptic elements = rotation sense).
Edges: Gamma0(p)-classes of ord-4 elements <-> 2 * (S-fixed points on P^1(F_p)), etc.;
we build explicit representatives x in Gamma0(p) and compute the class of x in A (sign c) and
of alpha x alpha^-1 in A (sign c/p).

Rational side (independent): Mayer-Vietoris: chibar(Gamma) = chibar(A)+chibar(B)-chibar(C)
= 2 - (1 - b1(Gamma0(p))) = 1 + b1(Gamma0(p)), b1 = 2 g0(p) + 1 (2 cusps).  We take g0(p) from
the cusp/elliptic data of brown_congruence (cross-checked there against GAP).

Prediction from arithmetic: #SL2(Z[1/p])-classes of x with x^2=-1 equals
[Z[1/p]^x : Nm(Z[1/p][i]^x)] * Pic(Z[1/p][i]) = 2 if p=2 or p=1 mod 4, 4 if p=3 mod 4;
C(x) = norm-one units of Z[1/p][i], infinite iff p splits in Q(i).  Same with Q(sqrt-3).
"""
from fractions import Fraction as Fr
from sympy import primerange
import sys
sys.path.insert(0, '.')
from brown_congruence import space, brown_psl2

def run(p, verbose=False):
    pts, Sx, Rx, Mx = space('G0', p)
    d = brown_psl2(Sx, Rx, Mx)
    e2, e3 = d['e2'], d['e3']
    g = d['g']
    # class graph per type. node classes in SL2(Z): ('4',+1),('4',-1),('6',+1),('6',-1),('3',+1),('3',-1)
    # (order, sign of c).  Centralizer orders: 4, 6, 6.
    cent = {'4': 4, '6': 6, '3': 6}
    nodes = [(side, o, s) for side in 'AB' for o in ('4', '6', '3') for s in (1, -1)]
    edges = []
    # explicit Gamma0(p) elliptic representatives: solve a^2 - t a + 1 = 0 mod p (x=[[a,b],[p,t-a]])
    for t, o in ((0, '4'), (1, '6'), (-1, '3')):
        sols = [a for a in range(p) if (a * a - t * a + 1) % p == 0]
        for a in sols:
            b = -(a * a - t * a + 1) // p
            x = [[a, b], [p, t - a]]
            assert x[0][0] * x[1][1] - x[0][1] * x[1][0] == 1
            for y in (x, inv(x)):        # y and y^-1 are not Gamma0(p)-conjugate (opposite rotation sense)
                sA = 1 if y[1][0] > 0 else -1
                yB = [[y[0][0], y[0][1] * p], [Fr(y[1][0], p), y[1][1]]]   # alpha y alpha^-1
                assert yB[1][0].denominator == 1
                sB = 1 if yB[1][0] > 0 else -1
                edges.append((('A', o, sA), ('B', o, sB), o))
    # number of edges per type must be 2*e2 (ord 4), 2*e3 (ord 6), 2*e3 (ord 3)
    assert sum(1 for e in edges if e[2] == '4') == 2 * e2
    assert sum(1 for e in edges if e[2] == '6') == 2 * e3 == sum(1 for e in edges if e[2] == '3')
    # components
    par = {v: v for v in nodes}
    def f(v):
        while par[v] != v: v = par[v]
        return v
    for a, b, o in edges: par[f(a)] = f(b)
    comps = {}
    for v in nodes: comps.setdefault(f(v), [[], []])[0].append(v)
    for e in edges: comps[f(e[0])][1].append(e)
    classes = []
    for r, (vs, es) in comps.items():
        o = vs[0][1]
        chi = Fr(len(vs), cent[o]) - Fr(len(es), cent[o])   # edge centralizer in Gamma0(p) is C_A(x) too
        b1 = len(es) - len(vs) + 1
        classes.append((o, chi, b1))
    chiG = Fr(p - 1, 12)
    lhs = 2 * chiG + sum(c[1] for c in classes)
    rhs = 1 + (2 * g + 1)
    # arithmetic predictions
    n4 = sum(1 for c in classes if c[0] == '4'); n3 = sum(1 for c in classes if c[0] == '3')
    pred4 = 2 if (p == 2 or p % 4 == 1) else 4
    pred3 = 2 if (p == 3 or p % 3 == 1) else 4
    inf4 = all(c[2] == 1 for c in classes if c[0] == '4'); fin4 = all(c[2] == 0 for c in classes if c[0] == '4')
    inf3 = all(c[2] == 1 for c in classes if c[0] in '36'); fin3 = all(c[2] == 0 for c in classes if c[0] in '36')
    ok_arith = (n4 == pred4 and n3 == pred3 and
                (inf4 if p % 4 == 1 else fin4) and (inf3 if p % 3 == 1 else fin3))
    # PSL2(Z[1/p]) : center {+-1} has order 2 ; chi(PSL) = 2 chi(SL); classes of PSL: images.
    # In PSL, x and -x identified; order-4 classes -> order-2 classes (S ~ -S = S^-1 so pairs merge? no:
    # S and -S=S^{-1} become equal in PSL), order 6 and order 3 classes pair up.
    return dict(p=p, e2=e2, e3=e3, g=g, lhs=lhs, rhs=rhs, classes=sorted(classes), ok=(lhs == rhs), ok_arith=ok_arith)

def inv(x):
    return [[x[1][1], -x[0][1]], [-x[1][0], x[0][0]]]
def trace(x):
    return x[0][0] + x[1][1]

if __name__ == '__main__':
    P = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    bad = 0
    for p in primerange(2, P + 1):
        r = run(p)
        if not (r['ok'] and r['ok_arith']):
            bad += 1; print("BAD", r)
        if p < 40 or p in (97, 101, 103, 107, 109, 113, 389, 997):
            terms = " + ".join(f"[{o}:{c}{'(inf C)' if b else ''}]" for o, c, b in r['classes'])
            print(f"p={p} (p mod 12 = {p%12}) g0={r['g']}: 2*({Fr(p-1,12)}) + {terms} = {r['lhs']} ; chibar = 2g0+2 = {r['rhs']}")
    print(f"primes <= {P}: bad = {bad}")
