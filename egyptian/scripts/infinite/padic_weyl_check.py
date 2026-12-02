"""Finite-quotient checks of the p-adic Weyl formula (padic_weyl.md).

mu(x^G) = |det(1 - Ad x)|_p / |C_G(x)|,  i.e.  c(x) = |C_G(x)| / |det(1-Ad x)|_p.

Example 1: G = H(O) x| <s>, O = Z_3[w] (w^2+w+1=0), H(O) = 3-dim Heisenberg over O
           (a,b,c)(a',b',c') = (a+a', b+b', c+c'+a b'),  s(a,b,c) = (w a, w b, w^2 c).
           G is pro-3, dim_Q3 g = 6, det(1-Ad s) = N(1-w)^2 N(1-w^2) = 27.
           Prediction: coset H s consists of 27 classes, each with c = 3*27 = 81; same for H s^2;
           total atomic mass 2/3, deficit 1/3.
Example 2: G = H_5(Z_3) x| <M>, H_5 = (v,c), v in Z_3^4, (v,c)(w,d) = (v+w, c+d+<v,w>/2),
           M = A (+) -A^{-T} on X (+) Y (A of order 3), multiplier -1, so M acts c -> -c; ord M = 6.
           det(1-Ad M) = 3*1*2 = 6, |6|_3 = 1/3.  Prediction: coset H M has 3 classes, each c = 18.
Example 3: Example 2 with the extra automorphism S = -1 on V (c fixed), G = H_5 x| <M,S>, |G/H| = 12.
           Prediction for coset H M: classes with sum of 1/c = 1/12, each c = 3*|C_G(y)|.
Brute force: classes in the coset of G/G_k (G_k = 3^k-congruence) by BFS under conjugation
by generators; c = |G_k| / |class|.
"""
import sys
from collections import Counter
from fractions import Fraction

def bfs_classes(coset, gens, mul, inv):
    seen = {}
    classes = []
    for y in coset:
        if y in seen:
            continue
        orb = [y]; seen[y] = len(classes)
        i = 0
        while i < len(orb):
            z = orb[i]; i += 1
            for g in gens:
                t = mul(mul(g, z), inv(g))
                if t not in seen:
                    seen[t] = len(classes); orb.append(t)
        classes.append(len(orb))
    return classes

def example1(k):
    N = 3 ** k
    # O/N: pairs (x0,x1) = x0 + x1 w
    def om(x, y):
        a0, a1 = x; b0, b1 = y
        # (a0+a1 w)(b0+b1 w) = a0b0 + (a0b1+a1b0) w + a1b1 w^2, w^2 = -1-w
        return ((a0*b0 - a1*b1) % N, (a0*b1 + a1*b0 - a1*b1) % N)
    def oa(x, y): return ((x[0]+y[0]) % N, (x[1]+y[1]) % N)
    def on(x): return ((-x[0]) % N, (-x[1]) % N)
    W = (0, 1); W2 = om(W, W); ONE = (1, 0); Z = (0, 0)
    def sig(h, j):
        a, b, c = h
        for _ in range(j % 3):
            a, b, c = om(W, a), om(W, b), om(W2, c)
        return (a, b, c)
    def hmul(h, g):
        return (oa(h[0], g[0]), oa(h[1], g[1]), oa(oa(h[2], g[2]), om(h[0], g[1])))
    def hinv(h):
        a, b, c = h
        return (on(a), on(b), oa(on(c), om(a, b)))
    def mul(x, y):
        return (hmul(x[0], sig(y[0], x[1])), (x[1] + y[1]) % 3)
    def inv(x):
        h, j = x
        hi = sig(hinv(h), -j)
        return (hi, (-j) % 3)
    els = [(x0, x1) for x0 in range(N) for x1 in range(N)]
    coset = [((a, b, c), 1) for a in els for b in els for c in els]
    gens = [((ONE, Z, Z), 0), ((W, Z, Z), 0), ((Z, ONE, Z), 0), ((Z, W, Z), 0), ((Z, Z, Z), 1)]
    cl = bfs_classes(coset, gens, mul, inv)
    order = 3 * N ** 6
    return Counter(order // s for s in cl), Fraction(len(coset), order)

def example23(k, withS):
    N = 3 ** k
    half = pow(2, -1, N)
    A = [[0, -1], [1, -1]]            # order 3, char poly t^2+t+1
    Ainv = [[-1, 1], [-1, 0]]
    # Q = -A^{-T}
    Q = [[-Ainv[j][i] for j in range(2)] for i in range(2)]
    def block(P, Qm):
        Mt = [[0]*4 for _ in range(4)]
        for i in range(2):
            for j in range(2):
                Mt[i][j] = P[i][j]; Mt[i+2][j+2] = Qm[i][j]
        return Mt
    M = block(A, Q)
    def form(v, w):   # <(x,y),(x',y')> = x.y' - y.x'
        return v[0]*w[2] + v[1]*w[3] - v[2]*w[0] - v[3]*w[1]
    def matv(Mt, v): return tuple(sum(Mt[i][j]*v[j] for j in range(4)) % N for i in range(4))
    # automorphism group element (m, s): M^m S^s, S = -1 on V; multiplier of M is -1, of S is +1
    def act(e, h):
        m, s = e
        v, c = h
        for _ in range(m):
            v = matv(M, v); c = -c
        if s:
            v = tuple((-x) % N for x in v)
        return (v, c % N)
    def emul(e, f): return ((e[0]+f[0]) % 6, (e[1]+f[1]) % 2)
    def einv(e): return ((-e[0]) % 6, (-e[1]) % 2)
    def hmul(h, g):
        return (tuple((x+y) % N for x, y in zip(h[0], g[0])), (h[1]+g[1]+half*form(h[0], g[0])) % N)
    def hinv(h): return (tuple((-x) % N for x in h[0]), (-h[1]) % N)
    def mul(x, y): return (hmul(x[0], act(x[1], y[0])), emul(x[1], y[1]))
    def inv(x):
        ei = einv(x[1]); return (act(ei, hinv(x[0])), ei)
    import itertools
    coset = [((v, c), (1, 0)) for v in itertools.product(range(N), repeat=4) for c in range(N)]
    zero = ((0, 0, 0, 0), 0)
    gens = [((tuple(1 if i == t else 0 for i in range(4)), 0), (0, 0)) for t in range(4)]
    gens.append((zero, (1, 0)))
    if withS:
        gens.append((zero, (0, 1)))
    cl = bfs_classes(coset, gens, mul, inv)
    nE = 12 if withS else 6
    order = nE * N ** 5
    return Counter(order // s for s in cl), Fraction(len(coset), order)

if __name__ == "__main__":
    for k in (1, 2):
        cs, mass = example1(k)
        print(f"Ex1 k={k}: coset H s classes {{c: mult}} = {dict(cs)}, sum 1/c = {sum(Fraction(m, c) for c, m in cs.items())}, coset mass {mass}")
        sys.stdout.flush()
    for withS in (False, True):
        for k in (1, 2):
            cs, mass = example23(k, withS)
            print(f"Ex{3 if withS else 2} k={k}: coset H M classes {dict(cs)}, sum 1/c = {sum(Fraction(m, c) for c, m in cs.items())}, coset mass {mass}")
            sys.stdout.flush()
