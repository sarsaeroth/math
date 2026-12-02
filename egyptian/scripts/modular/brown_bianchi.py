#!/usr/bin/env python3
r"""
brown_bianchi.py -- Brown's class equation for Bianchi groups PSL2(O_d), K = Q(sqrt(-d)).

Facts used (see brown.md):
 (a) chi(PSL2(O_d)) = 0 (lattice in PSL2(C); H^3 odd-dimensional).
 (b) RHS: Gamma acts properly cocompactly on the Borel-Serre bordification Xbar of H^3; |Gamma\Xbar| is a
     compact 3-manifold M whose boundary components are the underlying surfaces of the cusp
     cross-sections (Euclidean 2-orbifolds).  chi(M) = chi(dM)/2.  For d != 1,3 cusp groups are Z^2
     (units +-1), so dM = tori and chibar(Gamma) = 0; for d = 1 (cusp orbifold S^2(2,2,2,2)) and d = 3
     (S^2(3,3,3)) each cusp contributes 1, so chibar = h_K = 1.
 (c) Centralizers.  If x^2 = -1 then y = u + v sqrt(-d) x (u^2 - d v^2 = 1, Pell) lies in SL2(O_d), commutes
     with x and has infinite order unless d = 1.  If x^2 + x + 1 = 0 (or x^2 - x + 1 = 0) then
     y = u + v sqrt(-d) (2x +- 1) with u^2 - 3d v^2 = 1 works unless d = 3.  So every non-trivial torsion
     element has a virtually-Z centralizer (chi = 0), except order-2 elements for d=1 and order-3
     elements for d=3, whose fixed points in P^1(C) are K-rational (K[x] split): they fix a cusp.
This script
 1. verifies (c) on explicit torsion elements for many d (constructs y, checks commuting/det/integrality);
 2. for d = 1, 3 enumerates the torsion classes with finite centralizer by reducing to the cusp
    stabilizer Gamma_inf and searching for axis-reversing elements g (g(c) = inf), computes |C(x)|, and
    checks Brown:  sum 1/|C(x)| = 1.
"""
from fractions import Fraction as Fr
from itertools import product
import math

class K:
    """element a + b*t of Q(sqrt(-d)), t = sqrt(-d) (d = 1,2,...) or t = omega for d = 3 (t^2 = -t - 1)."""
    d = 1
    def __init__(s, a, b=0): s.a = Fr(a); s.b = Fr(b)
    def __add__(s, o): o = K.c(o); return K(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __neg__(s): return K(-s.a, -s.b)
    def __sub__(s, o): return s + (-K.c(o))
    def __rsub__(s, o): return K.c(o) - s
    def __mul__(s, o):
        o = K.c(o)
        if K.d == 3:  # t^2 = -t-1
            return K(s.a * o.a - s.b * o.b, s.a * o.b + s.b * o.a - s.b * o.b)
        return K(s.a * o.a - K.d * s.b * o.b, s.a * o.b + s.b * o.a)
    __rmul__ = __mul__
    def conj(s):
        if K.d == 3: return K(s.a - s.b, -s.b)   # conj(omega) = -1-omega
        return K(s.a, -s.b)
    def norm(s): return (s * s.conj()).a
    def inv(s):
        n = s.norm(); c = s.conj(); return K(c.a / n, c.b / n)
    def __truediv__(s, o): return s * K.c(o).inv()
    def __eq__(s, o): o = K.c(o); return s.a == o.a and s.b == o.b
    def __hash__(s): return hash((s.a, s.b))
    def integral(s): return s.a.denominator == 1 and s.b.denominator == 1   # O = Z[t] for d=1,2,3 mod 4.. see below
    def mod1(s):  # reduce mod O (O = Z[t])
        return K(s.a - math.floor(s.a), s.b - math.floor(s.b))
    @staticmethod
    def c(o): return o if isinstance(o, K) else K(o)
    def __repr__(s):
        nm = 'w' if K.d == 3 else ('i' if K.d == 1 else f'r{K.d}')
        return f"({s.a}+{s.b}{nm})"

def mm(x, y):
    return [[x[0][0]*y[0][0] + x[0][1]*y[1][0], x[0][0]*y[0][1] + x[0][1]*y[1][1]],
            [x[1][0]*y[0][0] + x[1][1]*y[1][0], x[1][0]*y[0][1] + x[1][1]*y[1][1]]]
def det(x): return x[0][0]*x[1][1] - x[0][1]*x[1][0]
def tr(x): return x[0][0] + x[1][1]
def madd(x, y): return [[x[i][j] + y[i][j] for j in range(2)] for i in range(2)]
def msc(c, x): return [[c * x[i][j] for j in range(2)] for i in range(2)]
I2 = lambda: [[K(1), K(0)], [K(0), K(1)]]

def pell(D):
    """fundamental solution u,v>0 of u^2 - D v^2 = 1 (D non-square), via sympy's continued fractions"""
    from sympy.solvers.diophantine.diophantine import diop_DN
    u, v = min((abs(a), abs(b)) for a, b in diop_DN(D, 1) if b != 0)
    assert u * u - D * v * v == 1
    return u, v

def part1(dlist):
    print("Part 1: explicit infinite-order centralizing elements y = u + v*sqrt(-d)*J (J^2 = -1 or -3)")
    for d in dlist:
        K.d = d
        if d == 3:
            continue   # omega-arithmetic: handled separately below (t = omega, sqrt(-3) = 1 + 2 omega)
        t = K(0, 1)    # sqrt(-d); O_d = Z[t] for d = 1, 2 (mod 4) ; for d = 3 mod 4 Z[t] is a suborder, fine for existence
        S = [[K(0), K(-1)], [K(1), K(0)]]
        R = [[K(0), K(-1)], [K(1), K(1)]]          # order 6, R^2 - R + 1 = 0, J = 2R - 1, J^2 = -3
        out = []
        for name, x, J, D in (("S (ord 2 in PSL)", S, S, d), ("R (ord 3 in PSL)", R, madd(msc(2, R), msc(-1, I2())), 3 * d)):
            if int(math.isqrt(D)) ** 2 == D:
                out.append(f"{name}: 'Pell' u^2-{D}v^2=1 trivial -> no such y (split case)"); continue
            u, v = pell(D)
            y = madd(msc(K(u), I2()), msc(v * t, J))
            assert det(y) == K(1) and mm(x, y) == mm(y, x)
            assert all(e.integral() for row in y for e in row)
            out.append(f"{name}: y = {u} + {v}*sqrt(-{d})*J, tr y = {tr(y)}  (infinite order)")
        print(f" d={d}: " + " | ".join(out))

def classes_split(d):
    """d = 1: order-2 classes; d = 3: order-3 classes. Gamma_inf in PSL: z -> e^2 z + e b."""
    K.d = d
    O_units = [K(1), K(-1), K(0, 1), K(0, -1)] if d == 1 else \
              [K(1), K(-1), K(0, 1), K(0, -1), K(1, 1), K(-1, -1)]   # +-1, +-w, +-(1+w) = -+w^2
    def red(c):     # canonical rep of c mod O and mod rotations of Gamma_inf (z -> eta z, eta in {e^2})
        cands = [(e * e * c).mod1() for e in O_units]
        return min(cands, key=lambda z: (z.a, z.b))
    # candidate classes: rotation x: z -> rho z + 2? ; center c in (1-rho)^-1 O / O, rho = e^2 (e unit, rho != 1)
    if d == 1:
        rhos = [K(-1)]
        centers = {red(K(Fr(a, 2), Fr(b, 2))) for a in range(2) for b in range(2)}
    else:
        w = K(0, 1); rhos = [w, w * w]
        lam = (K(1) - w).inv()
        centers = {red(lam * k) for k in range(3)}
    centers = sorted(centers, key=lambda z: (z.a, z.b))
    cand = [(c, r) for c in centers for r in rhos]
    # search g = [[al,be],[ga,de]] in SL2(O) with ga*c + de = 0 ; record g(inf) = al/ga
    def elems(B):
        for a, b in product(range(-B, B + 1), repeat=2):
            yield K(a, b)
    swaps = {}
    for c in centers:
        found = None
        for ga in elems(4):
            if ga == K(0): continue
            de = -ga * c
            if not de.integral(): continue
            for al in elems(4):
                be = (al * de - 1) / ga
                if be.integral():
                    found = red(al / ga); break
            if found is not None: break
        swaps[c] = found
    # fusion: (c, rho) ~ (swaps[c], rho^-1)   [axis reversal conjugates rotation by rho to rotation by rho^-1]
    par = {x: x for x in cand}
    def f(x):
        while par[x] != x: x = par[x]
        return x
    for c, r in cand:
        if swaps[c] is not None:
            par[f((c, r))] = f((swaps[c], r.inv()))
    comps = {}
    for x in cand: comps.setdefault(f(x), []).append(x)
    # centralizer order in PSL: rotations about the axis (|rotation group of Gamma_inf| = 2 for d=1, 3 for d=3)
    # times 2 if some axis-reversing element centralizes x, i.e. iff rho = rho^-1 (order 2) and a swap c->c exists
    res = []
    for k, v in comps.items():
        c, r = v[0]
        rot = 2 if d == 1 else 3
        cent = rot * (2 if (r == r.inv() and swaps[c] == c) else 1)
        res.append((v, cent))
    return centers, swaps, res

if __name__ == '__main__':
    part1([1, 2, 5, 6, 10, 13, 14, 17, 21, 22, 26, 29, 30])
    print("  (for d = 3 mod 4, O_d is bigger than Z[sqrt-d]; the same y works since Z[sqrt-d] c O_d.)")
    part1([7, 11, 15, 19, 23, 31, 43, 67, 163])
    # d = 3 ad hoc: x = S (x^2=-1): sqrt(-3) = 1 + 2w ; Pell u^2 - 3 v^2 = 1 -> (2,1)
    K.d = 3; w = K(0, 1); s3 = K(1) + 2 * w
    S = [[K(0), K(-1)], [K(1), K(0)]]
    y = madd(msc(K(2), I2()), msc(s3, S))
    assert det(y) == K(1) and mm(S, y) == mm(y, S)
    print(f" d=3: S commutes with y = 2 + sqrt(-3) S, tr y = {tr(y)} (infinite order); order-3 elements: split case")
    K.d = 1; i = K(0, 1)
    R = [[K(0), K(-1)], [K(1), K(1)]]; J = madd(msc(2, R), msc(-1, I2()))
    y = madd(msc(K(2), I2()), msc(i, J))
    assert det(y) == K(1) and mm(R, y) == mm(y, R)
    print(f" d=1: R commutes with y = 2 + i(2R-1), tr y = {tr(y)} (infinite order); order-2 elements: split case")
    print()
    for d in (1, 3):
        centers, swaps, res = classes_split(d)
        print(f"Part 2, d={d}: centers mod O/rotations: {centers}; axis-reversal c -> g(inf): {swaps}")
        tot = Fr(0)
        for v, cent in res:
            print(f"   class {v}: |C_PSL(x)| = {cent}")
            tot += Fr(1, cent)
        print(f"   Brown: chi(PSL2(O_{d})) = 0, other torsion classes chi = 0, finite-centralizer classes sum = {tot}; "
              f"chibar = 1 -> {'OK' if tot == 1 else 'FAIL'}")
