#!/usr/bin/env python3
"""Brute-force class equations (multiset of centralizer orders) of
SL_2(Z/p^n), GL_2(Z/p^n) and the Heisenberg group H(Z/p^n).

Method: enumerate the group, build the conjugation action of a generating
set as permutations (numpy), take connected components (scipy) = classes.
Output: dict centralizer order -> number of classes, checked against the
closed forms in approaches.md (section "Concrete results").

usage: python3 appr_sl2.py [maxsize]
"""
import sys
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components


def classes_from_perms(N, perms):
    rows = np.concatenate([np.arange(N)] * len(perms))
    cols = np.concatenate(perms)
    A = coo_matrix((np.ones(len(rows), dtype=np.int8), (rows, cols)), shape=(N, N))
    nc, lab = connected_components(A, directed=True, connection='weak')
    sizes = np.bincount(lab)
    return Counter(int(N // s) for s in sizes)  # centralizer order -> #classes


def mat_group(p, n, det_one):
    m = p ** n
    a, b, c, d = np.meshgrid(*[np.arange(m)] * 4, indexing='ij')
    a, b, c, d = (x.ravel() for x in (a, b, c, d))
    det = (a * d - b * c) % m
    keep = (det == 1) if det_one else (det % p != 0)
    a, b, c, d = a[keep], b[keep], c[keep], d[keep]
    code = ((a * m + b) * m + c) * m + d
    index = -np.ones(m ** 4, dtype=np.int64)
    index[code] = np.arange(len(code))
    return m, (a, b, c, d), index


def conj_perm(m, M, index, g):
    # x -> g x g^{-1}
    a, b, c, d = M
    ga, gb, gc, gd = g
    det = (ga * gd - gb * gc) % m
    inv = pow(int(det), -1, m)
    ia, ib, ic, id_ = gd * inv % m, -gb * inv % m, -gc * inv % m, ga * inv % m
    # g*x
    xa = (ga * a + gb * c) % m; xb = (ga * b + gb * d) % m
    xc = (gc * a + gd * c) % m; xd = (gc * b + gd * d) % m
    # (g x) g^{-1}
    ya = (xa * ia + xb * ic) % m; yb = (xa * ib + xb * id_) % m
    yc = (xc * ia + xd * ic) % m; yd = (xc * ib + xd * id_) % m
    return index[((ya * m + yb) * m + yc) * m + yd]


def sl2_classes(p, n, gl=False):
    m, M, index = mat_group(p, n, det_one=not gl)
    gens = [(1, 1, 0, 1), (1, 0, 1, 1)]
    if gl:
        # diag(r,1), r a generator of (Z/p^n)^* (p odd) or -1 and 5 (p=2)
        rs = [r for r in range(2, m) if np.gcd(r, p) == 1]
        gens += [(r, 0, 0, 1) for r in rs[:4]] + [(m - 1, 0, 0, 1)]
    perms = [conj_perm(m, M, index, g) for g in gens]
    return len(M[0]), classes_from_perms(len(M[0]), perms)


def heis_classes(p, n):
    m = p ** n
    a, b, c = (x.ravel() for x in np.meshgrid(*[np.arange(m)] * 3, indexing='ij'))
    N = m ** 3
    def idx(a, b, c):
        return (a % m * m + b % m) * m + c % m
    # (a,b,c)*(x,y,z) = (a+x, b+y, c+z+a*y); conj by (1,0,0): c -> c + b ; by (0,1,0): c -> c - a
    perms = [idx(a, b, c + b), idx(a, b, c - a)]
    return N, classes_from_perms(N, perms)


# ---------- closed forms (derived in approaches.md) ----------
def sl2_formula(p, n):
    """p odd. returns Counter centralizer order -> #classes."""
    G = p ** (3 * n - 2) * (p * p - 1)
    out = Counter({G: 2})
    for k in range(n):             # level k: A = d + p^k B, B non-scalar mod p
        r = n - k                  # B lives mod p^r
        # split / nonsplit regular semisimple types of B mod p
        cs = p ** (3 * k) * p ** (r - 1) * (p - 1)
        cn = p ** (3 * k) * p ** (r - 1) * (p + 1)
        cr = p ** (3 * k) * 2 * p ** r
        # numbers of classes: computed in approaches.md via element counts
        e_s, e_n, e_r = sl2_elements(p, n, k)
        out[cs] += e_s * cs // G
        out[cn] += e_n * cn // G
        out[cr] += e_r * cr // G
    return +out


def sl2_elements(p, n, k):
    """number of elements of SL_2(Z/p^n) of level k of each type (split, nonsplit, ramified),
    by direct enumeration of (d, B) data -- see approaches.md for the formula."""
    # elements = d*I + p^k*B, B mod p^{n-k} with B non-scalar mod p; parametrize by
    # (trace t, B) ... we just count via the formula below
    r = n - k
    q = p
    # count of A in SL_2 with A ≡ scalar mod p^k but not mod p^{k+1}:
    # |{A ≡ ±1-ish scalar mod p^k}| handled by formula from approaches.md
    G = q ** (3 * n - 2) * (q * q - 1)
    # number of elements whose image mod p^k is scalar (±1 mod p^k in SL_2): 2*p^{3(n-k)} for k>=1
    def scalar_mod(j):
        if j == 0:
            return G
        return 2 * q ** (3 * (n - j))
    tot = scalar_mod(k) - scalar_mod(k + 1) if k + 1 <= n else scalar_mod(k)
    # among them, B mod p is non-scalar with: split char poly (distinct roots),
    # nonsplit, repeated root. Fractions among non-scalar 2x2 over F_p with fixed
    # "level-k" constraint are uniform: for k = 0, use SL_2(F_p) counts lifted;
    # for k >= 1 B is an arbitrary non-scalar trace-zero-adjusted matrix.
    if k == 0:
        # SL_2(F_p): split regular semisimple p(p+1)(p-3)/2, nonsplit p(p-1)^2/2... (elements)
        s = q * (q + 1) * (q - 3) // 2
        ns = q * (q - 1) * (q - 1) // 2
        rr = 2 * (q * q - 1)        # non-scalar with eigenvalue ±1 repeated
        lift = q ** (3 * (n - 1))
        return s * lift, ns * lift, rr * lift
    # k >= 1: A = ±(1 + p^k B'), det 1 => tr B' ≡ 0 mod p (to first order), B' mod p a
    # nonzero trace-zero matrix: split (det B' a nonzero -square): p(p+1)/2*(p-1),
    # nonsplit: p(p-1)/2*(p-1), nilpotent nonzero: p^2-1
    s = (q - 1) * q * (q + 1) // 2
    ns = (q - 1) * q * (q - 1) // 2
    rr = q * q - 1
    frac = Fraction(tot, s + ns + rr)
    return int(s * frac), int(ns * frac), int(rr * frac)


def heis_formula(p, n):
    out = Counter({p ** (3 * n): p ** n})
    for k in range(n):
        out[p ** (2 * n + k)] += p ** (2 * n - k) - p ** (2 * n - k - 2)
    return out


if __name__ == '__main__':
    maxsize = int(sys.argv[1]) if len(sys.argv) > 1 else 3_000_000
    print("Heisenberg H(Z/p^n): centralizer order -> #classes")
    for p in (2, 3, 5, 7):
        for n in range(1, 6):
            if p ** (3 * n) > maxsize:
                break
            N, cl = heis_classes(p, n)
            ok = cl == heis_formula(p, n)
            print(f"  p={p} n={n} k={sum(cl.values())} formula_ok={ok}")
    print("SL_2(Z/p^n):")
    for p in (3, 5, 7, 11):
        for n in range(1, 5):
            if p ** (3 * n) > maxsize:
                break
            N, cl = sl2_classes(p, n)
            f = sl2_formula(p, n)
            assert sum(Fraction(v, c) for c, v in cl.items()) == 1
            print(f"  p={p} n={n} |G|={N} k={sum(cl.values())} formula_ok={cl == f}")
            print("    ", sorted(cl.items()))
            if cl != f:
                print("     formula:", sorted(f.items()))


# ---------- orbit method check: adjoint orbits of SL_2(Z/p^n) on sl_2(Z/p^n) ----------
def sl2_lie_orbits(p, n):
    """stabilizer order -> #orbits for SL_2(Z/p^n) acting on trace-zero 2x2 matrices."""
    m = p ** n
    a, b, c = (x.ravel() for x in np.meshgrid(*[np.arange(m)] * 3, indexing='ij'))
    N = m ** 3
    G = p ** (3 * n - 2) * (p * p - 1)
    def idx(a, b, c):
        return (a % m * m + b % m) * m + c % m
    # X = [[a,b],[c,-a]]; conj by u=[[1,1],[0,1]]: uXu^-1 = [[a+c, b-2a-c],[c, -a-c]]
    # conj by l=[[1,0],[1,1]]: lXl^-1 = [[a-b, b],[c+2a-b, -a+b]]
    perms = [idx(a + c, b - 2 * a - c, c), idx(a - b, b, c + 2 * a - b)]
    rows = np.concatenate([np.arange(N)] * 2); cols = np.concatenate(perms)
    A = coo_matrix((np.ones(len(rows), dtype=np.int8), (rows, cols)), shape=(N, N))
    nc, lab = connected_components(A, directed=True, connection='weak')
    sizes = np.bincount(lab)
    return Counter(int(G // s) for s in sizes)


def sl2_lie_formula(p, n):
    G = p ** (3 * n - 2) * (p * p - 1)
    out = Counter({G: 1})
    for k in range(n):
        out[(p - 1) * p ** (n + 2 * k - 1)] += (p - 1) // 2 * p ** (n - k - 1)
        out[(p + 1) * p ** (n + 2 * k - 1)] += (p - 1) // 2 * p ** (n - k - 1)
        out[2 * p ** (n + 2 * k)] += 2 * p ** (n - k - 1)
    return out


def sl2_closed(p, n):
    """closed form of the class equation of SL_2(Z/p^n), p odd (approaches.md, Thm S)."""
    G = p ** (3 * n - 2) * (p * p - 1)
    out = Counter({G: 2})
    out[(p - 1) * p ** (n - 1)] += (p - 3) // 2 * p ** (n - 1)
    out[(p + 1) * p ** (n - 1)] += (p - 1) // 2 * p ** (n - 1)
    out[2 * p ** n] += 4 * p ** (n - 1)
    for k in range(1, n):
        out[(p - 1) * p ** (n + 2 * k - 1)] += (p - 1) * p ** (n - k - 1)
        out[(p + 1) * p ** (n + 2 * k - 1)] += (p - 1) * p ** (n - k - 1)
        out[2 * p ** (n + 2 * k)] += 4 * p ** (n - k - 1)
    return +out


if __name__ == '__main__':
    print("closed form vs brute force / element-count formula, and Lie algebra orbits:")
    for p in (3, 5, 7, 11, 13):
        for n in range(1, 5):
            if p ** (3 * n) > maxsize:
                break
            lie = sl2_lie_orbits(p, n)
            print(f"  p={p} n={n} closed==elementcount: {sl2_closed(p, n) == sl2_formula(p, n)}"
                  f"  lie_formula_ok={lie == sl2_lie_formula(p, n)}  #orbits={sum(lie.values())}")
