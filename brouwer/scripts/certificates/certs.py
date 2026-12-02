# Spectral certificates  Q*M <= sum_A a u u^T + Y*I  (PSD order), checked exactly as in CertDefs.lean.
import numpy as np
from fractions import Fraction
from math import lcm, gcd
import sympy

def diffL(a, b):
    return [x for x in a if x not in b]

def posL(a, x):
    return sum(1 for y in a if y < x)

def sgnExp(a, b):
    return sum(posL(a, x) for x in diffL(a, b))

def lgram(a, b):
    d = len(diffL(a, b))
    if d == 0:
        return len(a)
    if d == 1:
        return 1 if (sgnExp(a, b) + sgnExp(b, a)) % 2 == 0 else -1
    return 0

def gram(Z):
    return [[lgram(a, b) for b in Z] for a in Z]

def adjN(H, Y):
    return sum(1 for F in Y if len(diffL(H, F)) == 1)

def e2L(Y):
    return sum(adjN(F, Y) for F in Y)

def check(Z, t, bound, c):
    """exact mirror of certOK"""
    Q, Y, A, B = c
    f = len(Z)
    if Q <= 0 or Y < 0 or any(a < 0 for a, _ in A) or any(b < 0 for b, _ in B):
        return False
    M = gram(Z)
    vg = lambda u, i: u[i] if i < len(u) else 0
    tr = sum(a * sum(vg(u, i) ** 2 for i in range(f)) for a, u in A) + t * Y
    if tr > Q * bound:
        return False
    R = [[sum(a * vg(u, i) * vg(u, j) for a, u in A) - sum(b * vg(w, i) * vg(w, j) for b, w in B)
          - Q * M[i][j] + (Y if i == j else 0) for j in range(f)] for i in range(f)]
    for i in range(f):
        off = sum(abs(R[i][j]) + abs(R[j][i]) for j in range(f) if j != i)
        if off > 2 * R[i][i]:
            return False
    return True

def topsum(Z, t):
    M = np.array(gram(Z), dtype=float)
    lam = np.sort(np.linalg.eigvalsh(M))[::-1]
    return float(lam[:t].sum())

def numeric_cert(Z, t, bound):
    M = np.array(gram(Z), dtype=float)
    f = len(Z)
    lam, V = np.linalg.eigh(M)
    order = np.argsort(-lam)
    lam = lam[order]; V = V[:, order]
    St = float(lam[:t].sum())
    margin = bound - St
    if margin < 1e-7:
        return None
    if t >= f:
        y = 0.0
        top = list(range(f))
        delta = margin / (4 * f)
    else:
        lt = lam[t - 1]
        below = [l for l in lam if l < lt - 1e-9]
        gap = (lt - max(below)) if below else 1.0
        ntop = sum(1 for l in lam if l >= lt - 1e-9)
        eta = min(margin / (4 * max(1, ntop)), gap / 2)
        y = max(0.0, lt - eta)
        top = [i for i in range(f) if lam[i] > y]
        delta = min(eta / 2 if eta > 0 else margin, margin / (4 * max(1, len(top))))
        if y == 0.0:
            top = list(range(f))
    for s_exp in range(3, 12):
        s = 10 ** s_exp
        D = 10 ** 4
        Q = s * s * D
        Yi = int(np.floor(y * Q))
        A = []; B = []
        for i in range(f):
            u = [int(round(s * x)) for x in V[:, i]]
            if i in top:
                a = int(round((lam[i] - y + delta) * D))
                if a > 0:
                    A.append((a, u))
            else:
                b = int(np.floor((y - lam[i] - delta) * D))
                if b > 0:
                    B.append((b, u))
        c = (Q, Yi, A, B)
        if check(Z, t, bound, c):
            return c
    return 'FAIL'

def ldl_sos(Mx):
    """exact LDL^T of a rational PSD sympy Matrix: list of (d, l) with Mx = sum d l l^T, d >= 0"""
    n = Mx.shape[0]
    A = [[Fraction(int(sympy.fraction(Mx[i, j])[0]), int(sympy.fraction(Mx[i, j])[1])) for j in range(n)]
         for i in range(n)]
    out = []
    for p in range(n):
        d = A[p][p]
        if d < 0:
            raise ValueError('not PSD')
        if d == 0:
            if any(A[p][j] != 0 for j in range(n)):
                raise ValueError('not PSD (zero pivot)')
            continue
        l = [A[i][p] / d for i in range(n)]
        out.append((d, l))
        for i in range(n):
            for j in range(n):
                A[i][j] -= d * l[i] * l[j]
    return out

def exact_cert(Z, t, bound):
    """for tight classes: exact spectral projection certificate (needs a rational top-t eigenspace)."""
    f = len(Z)
    M = sympy.Matrix(gram(Z))
    x = sympy.symbols('x')
    lam = np.sort(np.linalg.eigvalsh(np.array(gram(Z), dtype=float)))[::-1]
    # choose y rational in [lam_{t+1}, lam_t]
    lt = lam[t - 1]
    if t < f and lam[t] > lt - 1e-9:
        y = sympy.Rational(int(round(lt)))      # tie at the boundary: must be an integer eigenvalue
        if abs(float(y) - lt) > 1e-9:
            return None
    elif t < f:
        y = sympy.nsimplify((lt + lam[t]) / 2, tolerance=1e-3, rational=True)
        y = sympy.Rational(int(np.floor(((lt + lam[t]) / 2) * 1000)), 1000)
    else:
        y = sympy.Integer(0)
    # projection onto eigenvalues > y: product of the irreducible factors with all roots > y
    cp = M.charpoly(x).as_expr()
    facs = sympy.factor_list(cp)[1]
    q = sympy.Integer(1)
    for fac, mult in facs:
        roots = [complex(r) for r in sympy.Poly(fac, x).nroots(n=30)]
        above = [r.real > float(y) + 1e-9 for r in roots]
        if all(above):
            q = q * fac ** mult
        elif any(above):
            return None
    qM = sympy.Poly(q, x)
    QM = sympy.zeros(f, f)
    for (deg,), coef in qM.terms():
        QM += coef * M ** deg
    Bs = QM.nullspace()
    if Bs:
        Bm = sympy.Matrix.hstack(*Bs)
        P = Bm * (Bm.T * Bm).inv() * Bm.T
    else:
        P = sympy.zeros(f, f)
    I = sympy.eye(f)
    Z1 = P * (M - y * I) * P
    W = (I - P) * (y * I - M) * (I - P)
    A = ldl_sos(Z1); B = ldl_sos(W)
    dens = [y.q]
    vecA = []; vecB = []
    for (d, l), store in [(p, vecA) for p in A] + [(p, vecB) for p in B]:
        cl = 1
        for v in l:
            cl = lcm(cl, v.denominator)
        u = [int(v * cl) for v in l]
        g = 0
        for v in u:
            g = gcd(g, v)
        u = [v // g for v in u]
        coef = d * Fraction(g * g, cl * cl)    # d l l^T = coef u u^T
        store.append((coef, u))
        dens.append(coef.denominator)
    Q = 1
    for dd in dens:
        Q = lcm(Q, dd)
    Ai = [(int(cf * Q), u) for cf, u in vecA]
    Bi = [(int(cf * Q), u) for cf, u in vecB]
    c = (Q, int(y * Q), Ai, Bi)
    return c if check(Z, t, bound, c) else None

def make_cert(Z, t, bound):
    c = numeric_cert(Z, t, bound)
    if c is None or c == 'FAIL':
        c2 = exact_cert(Z, t, bound)
        if c2 is None:
            return None, ('tight-nonrational' if c is None else 'numeric-fail')
        return c2, 'exact'
    return c, 'numeric'
