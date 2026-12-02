"""Atkin-Lehner quotients of X0(N): fixed points, signatures, Brown class equations.

Fixed points of w_Q (Q || N, M = N/Q) on Y0(N) are counted as CM points (E, C):
  (E, C) is w_Q-fixed  <=>  exists alpha in End(E), alpha^2 in -Q * units, ker(alpha) = C_Q,
  alpha(C_M) = C_M.
alpha = sqrt(-Q) (trace 0) with O' = End(E) in {Z[sqrt -Q], Z[(1+sqrt -Q)/2] (Q = 3 mod 4)}
(cyclicity of ker alpha excludes larger overorders), plus alpha = 1+i (Q = 2, O' = Z[i]).
For each O' the count is h(O') * prod_{p | M} s_p(O'), s_p = number of Z[alpha]-stable cyclic
subgroups of order p^k in O'/p^k, computed by brute force (this handles p = 2 | M with
Q = 3 mod 4, where Z[alpha] != O' locally).  For O' = Z[i], Z[omega] we count orbits of the
unit group (Burnside); orbits fixed by the units are the elliptic points of Gamma0(N).
Cusps fixed by w_Q are counted directly (Cremona's cusp-equivalence criterion).
"""
from math import gcd, isqrt
from functools import lru_cache
from itertools import combinations
from fractions import Fraction as Fr
from sympy import factorint, divisors, totient


# ---------------- class numbers of orders -----------------
@lru_cache(maxsize=None)
def h_form(D):
    """Number of SL2(Z)-classes of primitive positive definite forms of discriminant D < 0."""
    assert D < 0 and D % 4 in (0, 1)
    h = 0
    a = 1
    while 3 * a * a <= -D:
        for b in range(-a + 1, a + 1):
            if (b * b - D) % (4 * a):
                continue
            c = (b * b - D) // (4 * a)
            if c < a:
                continue
            if c == a and b < 0:
                continue
            if gcd(gcd(a, abs(b)), c) != 1:
                continue
            h += 1
        a += 1
    return h


# ---------------- local stable-subgroup counts -----------------
def mult_matrix(D, a, b):
    """Matrix (columns = images of 1, w) of multiplication by a + b*w on O_D = Z[w],
    w = (D + sqrt D)/2, w^2 = D w - (D^2 - D)/4."""
    n = (D * D - D) // 4
    return ((a, -b * n), (b, a + b * D))  # rows


def cyclic_subgroups(pk, p):
    """Generators of cyclic subgroups of order p^k in (Z/p^k)^2, normalised."""
    gens = [(1, y) for y in range(pk)]
    gens += [(p * z, 1) for z in range(pk // p)]
    return gens


def normalise(v, pk, p):
    x, y = v[0] % pk, v[1] % pk
    if x % p:
        inv = pow(x, -1, pk)
        return (1, y * inv % pk)
    inv = pow(y, -1, pk)  # y must be a unit since the subgroup is cyclic of full order
    return (x * inv % pk, 1)


def apply(A, v, pk):
    return ((A[0][0] * v[0] + A[0][1] * v[1]) % pk, (A[1][0] * v[0] + A[1][1] * v[1]) % pk)


def stable_set(A, p, k):
    pk = p ** k
    out = []
    for v in cyclic_subgroups(pk, p):
        w = apply(A, v, pk)
        # stable iff A v in <v>; v has a coordinate equal to 1
        if v[0] == 1:
            lam = w[0]
            ok = (w[1] - lam * v[1]) % pk == 0
        else:
            lam = w[1]
            ok = (w[0] - lam * v[0]) % pk == 0
        if ok:
            out.append(v)
    return out


# ---------------- fixed points of w_Q -----------------
def cm_data(Q):
    """List of (D, alpha=(a,b) in basis of O_D, unit=(a,b) or None, unit order mod +-1)."""
    out = []
    if Q == 2:
        # O = Z[i], D=-4, w = -2+i, i = 2+w, alpha = 1+i = 3+w ; unit i of order 2 in Aut/+-1
        out.append((-4, (3, 1), (2, 1), 2))
    D = -4 * Q  # alpha = sqrt(-Q) = sqrt(D)/2 = w - D/2
    out.append((D, (-D // 2, 1), None, 1))
    if Q % 4 == 3:
        D = -Q  # alpha = sqrt(-Q) = sqrt(D) = 2w - D
        if Q == 3:
            out.append((D, (-D, 2), (1, 1), 3))  # zeta3 = 1 + w
        else:
            out.append((D, (-D, 2), None, 1))
    return out


@lru_cache(maxsize=None)
def nu_cm(N, Q):
    """Fixed points of w_Q on Y0(N): returns dict with keys
    'e1' (fixed points that are not elliptic for Gamma0(N)), 'e2', 'e3', and 'terms'
    (list of (D, h(D), local product, contribution))."""
    M = N // Q
    fM = factorint(M)
    res = {'e1': 0, 'e2': 0, 'e3': 0, 'terms': []}
    for D, al, unit, uord in cm_data(Q):
        A = mult_matrix(D, *al)
        if unit is None:
            prod = 1
            for p, k in fM.items():
                prod *= len(stable_set(A, p, k))
            h = h_form(D)
            res['e1'] += h * prod
            res['terms'].append((D, h, prod, h * prod))
        else:
            U = mult_matrix(D, *unit)
            sets = {p: stable_set(A, p, k) for p, k in fM.items()}
            tot = 1
            fixed = 1
            for p, k in fM.items():
                pk = p ** k
                tot *= len(sets[p])
                fixed *= sum(1 for v in sets[p] if normalise(apply(U, v, pk), pk, p) == v)
            # unit group mod +-1 cyclic of order uord (2 or 3): Burnside
            orbits = (tot + (uord - 1) * fixed) // uord
            assert (tot + (uord - 1) * fixed) % uord == 0
            ell = fixed  # orbits of size 1 = elliptic points of Gamma0(N)
            res['e2' if uord == 2 else 'e3'] += ell
            res['e1'] += orbits - ell
            res['terms'].append((D, 1, (tot, fixed), orbits))
    return res


# ---------------- cusps -----------------
def cusp_reps(N):
    reps = []
    for d in divisors(N):
        g = gcd(d, N // d)
        for a in range(1, g + 1) if g > 1 else [1]:
            if gcd(a, g) != 1:
                continue
            aa = a
            while gcd(aa, d) != 1:
                aa += g
            reps.append((aa, d))
    return reps


def cusp_equiv(c1, c2, N):
    """Cremona, Algorithms for modular elliptic curves, Prop. 2.2.3."""
    u1, v1 = c1
    u2, v2 = c2
    s1 = pow(u1, -1, v1) if v1 > 1 else 0
    s2 = pow(u2, -1, v2) if v2 > 1 else 0
    m = gcd(v1 * v2, N)
    return (s1 * v2 - s2 * v1) % m == 0


def cusp_normal(u, v, N):
    if v == 0:
        return (1, N)  # infinity ~ 1/N
    if v < 0:
        u, v = -u, -v
    g = gcd(u, v)
    u, v = u // g, v // g
    return (u, v)


def cusp_index(c, reps, N):
    u, v = c
    d = gcd(v, N)
    hits = [i for i, r in enumerate(reps) if r[1] == d and cusp_equiv((u, v), r, N)]
    assert len(hits) == 1, (c, hits)
    return hits[0]


def wq_matrix(N, Q):
    M = N // Q
    # Q a - M b = 1
    a = pow(Q, -1, M) if M > 1 else 1
    b = (Q * a - 1) // M if M > 1 else Q * a - 1
    assert Q * a - M * b == 1
    return ((Q * a, b), (N, Q))


@lru_cache(maxsize=None)
def cusp_perm(N, Q):
    reps = cusp_reps(N)
    (A, B), (C, Dd) = wq_matrix(N, Q)
    perm = []
    for (u, v) in reps:
        c = cusp_normal(A * u + B * v, C * u + Dd * v, N)
        perm.append(cusp_index(c, reps, N))
    return tuple(perm)


# ---------------- Gamma0(N) data -----------------
def mu0(N):
    r = N
    for p in factorint(N):
        r = r * (p + 1) // p
    return r


def eps2(N):
    if N % 4 == 0:
        return 0
    r = 1
    for p in factorint(N):
        r *= 1 + (0 if p == 2 else (1 if p % 4 == 1 else -1))
    return r


def eps3(N):
    if N % 9 == 0:
        return 0
    r = 1
    for p in factorint(N):
        r *= 1 + (0 if p == 3 else (1 if p % 3 == 1 else -1))
    return r


def ncusps(N):
    return sum(int(totient(gcd(d, N // d))) for d in divisors(N))


def g0(N):
    v = Fr(mu0(N), 12) - Fr(eps2(N), 4) - Fr(eps3(N), 3) - Fr(ncusps(N), 2) + 1
    assert v.denominator == 1
    return int(v)


def exact_divisors(N):
    return [Q for Q in divisors(N) if gcd(Q, N // Q) == 1]


def al_mult(Q1, Q2):
    return Q1 * Q2 // gcd(Q1, Q2) ** 2


def al_subgroups(N):
    """All subgroups of the Atkin-Lehner group, as frozensets of exact divisors (contain 1)."""
    Qs = [Q for Q in exact_divisors(N) if Q > 1]
    subs = set()
    frontier = {frozenset([1])}
    subs |= frontier
    while frontier:
        new = set()
        for H in frontier:
            for Q in Qs:
                if Q in H:
                    continue
                K = set(H) | {al_mult(Q, h) for h in H}
                K = frozenset(K)
                if K not in subs:
                    new.add(K)
        subs |= new
        frontier = new
    return sorted(subs, key=lambda H: (len(H), sorted(H)))


def nu_total(N, Q):
    r = nu_cm(N, Q)
    perm = cusp_perm(N, Q)
    fc = sum(1 for i, j in enumerate(perm) if i == j)
    return r['e1'] + r['e2'] + r['e3'] + fc, fc


def signature(N, H):
    """Signature of Gamma0(N)+H (H a subgroup of the AL group, as set of Q's).
    Returns dict: mu (index-normalised volume: chi = -mu/6), g (Riemann-Hurwitz), cusps,
    elliptic counts {2: , 3:, 4:, 6:}."""
    n = len(H)
    F1 = 0
    F2 = 0
    F3 = 0
    cfix = 0
    nusum = 0
    for Q in H:
        if Q == 1:
            continue
        r = nu_cm(N, Q)
        F1 += r['e1']
        F2 += r['e2']
        F3 += r['e3']
        tot, fc = nu_total(N, Q)
        cfix += fc
        nusum += tot
    e2, e3 = eps2(N), eps3(N)
    c = ncusps(N)
    ell = {}
    ell[2] = Fr(F1, n // 2) if n > 1 else 0
    ell[2] += Fr(e2 - F2, n)
    ell[4] = Fr(F2, n // 2) if n > 1 else 0
    ell[3] = Fr(e3 - F3, n)
    ell[6] = Fr(F3, n // 2) if n > 1 else 0
    cusps = Fr(c + cfix, n)  # Burnside
    for k, v in ell.items():
        assert v.denominator == 1, (N, H, k, v)
    assert cusps.denominator == 1
    gg = g0(N)
    # Riemann-Hurwitz for the cover X0(N) -> X0(N)/H (fixed points include cusps)
    gq = Fr(2 * gg - 2 - nusum, 2 * n) + 1
    assert gq.denominator == 1, (N, H, gq)
    return {'mu': Fr(mu0(N), n), 'g': int(gq), 'c': int(cusps),
            'ell': {k: int(v) for k, v in ell.items()}}


def brown_sides(sig):
    lhs = 2 - 2 * sig['g'] - sig['c']
    rhs = -sig['mu'] / 6 + sum(Fr(m - 1, m) * v for m, v in sig['ell'].items())
    return lhs, rhs
