#!/usr/bin/env python3
"""Build space-group data (primitive setting) for the crystallographic class-equation study.

Output: cryst_groups.json, a list of records
  {name, number, dim, H: [n x n int matrices], t: [[num,den],...] per element (t_h mod Z^n)}
in a PRIMITIVE lattice basis, so that Gamma = {(t_h + w, h) : w in Z^n, h in H} with affine
multiplication (v,h)(w,k) = (v + h w, hk).

2D: the 17 wallpaper groups, hand-coded (IT settings), closed under multiplication.
3D: all 230 space groups from spglib's Hall-symbol database (first/standard Hall setting),
converted from the conventional (possibly centred) cell to a primitive basis.
Needs spglib (run with the scratchpad venv); the JSON is then self-contained.
"""
import json, sys
from fractions import Fraction as F
from itertools import product
import numpy as np
import sympy
from sympy.matrices.normalforms import hermite_normal_form


def frac_vec(v, den=48):
    return tuple(F(x).limit_denominator(den) % 1 for x in v)


def close_group(gens, cent):
    """gens: list of (R tuple-of-tuples, t tuple of Fractions); close modulo lattice Z^n + cent."""
    n = len(gens[0][0])
    I = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
    ops = {I: tuple(F(0) for _ in range(n))}
    frontier = list(ops.items())
    while frontier:
        new = []
        for (R, t) in frontier:
            for (S, s) in gens:
                RS = tuple(tuple(sum(R[i][l] * S[l][j] for l in range(n)) for j in range(n)) for i in range(n))
                ts = tuple((t[i] + sum(R[i][l] * s[l] for l in range(n))) % 1 for i in range(n))
                if RS not in ops:
                    ops[RS] = ts
                    new.append((RS, ts))
        frontier = new
    out = []
    for R, t in ops.items():
        out.append((R, t))
        for c in cent:
            out.append((R, tuple((t[i] + c[i]) % 1 for i in range(n))))
    return out


def to_primitive(ops):
    """ops: full list (R, t) in conventional basis incl. centring copies. Return dict R'->t'."""
    n = len(ops[0][0])
    I = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
    cent = [t for (R, t) in ops if R == I and any(x != 0 for x in t)]
    den = 1
    for c in cent:
        for x in c:
            den = np.lcm(den, x.denominator)
    gensL = [[den * int(i == j) for i in range(n)] for j in range(n)] + [[int(x * den) for x in c] for c in cent]
    M = sympy.Matrix(gensL).T  # columns generate den*L
    Hm = hermite_normal_form(M)
    Hm = Hm[:, [j for j in range(Hm.shape[1]) if any(Hm[:, j])]]
    assert Hm.shape[1] == n, Hm
    P = Hm / den  # columns: basis of L in conventional coords
    Pi = P.inv()
    assert abs(P.det()) * (len(cent) + 1) == 1
    prim = {}
    for (R, t) in ops:
        Rp = Pi * sympy.Matrix(R) * P
        assert all(x.is_integer for x in Rp), Rp
        tp = Pi * sympy.Matrix([sympy.Rational(x.numerator, x.denominator) for x in t])
        key = tuple(tuple(int(Rp[i, j]) for j in range(n)) for i in range(n))
        tv = tuple(F(int(sympy.fraction(x)[0]), int(sympy.fraction(x)[1])) % 1 for x in tp)
        if key in prim:
            d = [(a - b) % 1 for a, b in zip(prim[key], tv)]
            assert all(x == 0 for x in d), (key, prim[key], tv)  # differ by L-vector => 0 mod Z^n in prim basis
        else:
            prim[key] = tv
    return prim


def check_cocycle(prim):
    n = len(next(iter(prim)))
    for (R, t), (S, s) in product(prim.items(), repeat=2):
        RS = tuple(tuple(sum(R[i][l] * S[l][j] for l in range(n)) for j in range(n)) for i in range(n))
        assert RS in prim
        ts = [(t[i] + sum(R[i][l] * s[l] for l in range(n)) - prim[RS][i]) for i in range(n)]
        assert all(x.denominator == 1 for x in ts)


def rec(name, number, prim):
    check_cocycle(prim)
    n = len(next(iter(prim)))
    return {"name": name, "number": number, "dim": n,
            "H": [list(map(list, R)) for R in prim],
            "t": [[[x.numerator, x.denominator] for x in prim[R]] for R in prim]}


def wallpaper():
    h = F(1, 2)
    z = F(0)
    one = ((1, 0), (0, 1)); m1 = ((-1, 0), (0, -1))
    mx = ((-1, 0), (0, 1)); my = ((1, 0), (0, -1))
    r4 = ((0, -1), (1, 0)); d = ((0, 1), (1, 0))
    r3 = ((0, -1), (1, -1)); r6 = ((1, -1), (1, 0))
    md = ((0, -1), (-1, 0))
    G = [
        ("p1", 1, [(one, (z, z))], []),
        ("p2", 2, [(m1, (z, z))], []),
        ("pm", 3, [(mx, (z, z))], []),
        ("pg", 4, [(mx, (z, h))], []),
        ("cm", 5, [(mx, (z, z))], [(h, h)]),
        ("pmm", 6, [(mx, (z, z)), (my, (z, z))], []),
        ("pmg", 7, [(m1, (z, z)), (mx, (h, z))], []),
        ("pgg", 8, [(m1, (z, z)), (mx, (h, h))], []),
        ("cmm", 9, [(mx, (z, z)), (my, (z, z))], [(h, h)]),
        ("p4", 10, [(r4, (z, z))], []),
        ("p4m", 11, [(r4, (z, z)), (mx, (z, z))], []),
        ("p4g", 12, [(r4, (z, z)), (mx, (h, h))], []),
        ("p3", 13, [(r3, (z, z))], []),
        ("p3m1", 14, [(r3, (z, z)), (md, (z, z))], []),
        ("p31m", 15, [(r3, (z, z)), (d, (z, z))], []),
        ("p6", 16, [(r6, (z, z))], []),
        ("p6m", 17, [(r6, (z, z)), (d, (z, z))], []),
    ]
    out = []
    for name, num, gens, cent in G:
        ops = close_group(gens, cent)
        out.append(rec(name, num, to_primitive(ops)))
    return out


def spacegroups():
    import spglib
    out, seen = [], set()
    for hall in range(1, 531):
        st = spglib.get_spacegroup_type(hall)
        if st.number in seen:
            continue
        seen.add(st.number)
        sym = spglib.get_symmetry_from_database(hall)
        ops = [(tuple(map(tuple, R.tolist())), frac_vec(t)) for R, t in zip(sym["rotations"], sym["translations"])]
        out.append(rec(st.international_short, st.number, to_primitive(ops)))
    assert len(out) == 230
    return out


if __name__ == "__main__":
    data = wallpaper() + spacegroups()
    for r in data:
        print(r["dim"], r["number"], r["name"], len(r["H"]))
    json.dump(data, open(sys.argv[1] if len(sys.argv) > 1 else "cryst_groups.json", "w"))
