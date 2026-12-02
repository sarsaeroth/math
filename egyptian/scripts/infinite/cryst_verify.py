#!/usr/bin/env python3
"""Class equations of finite quotients Gamma/mZ^n of crystallographic groups, and comparison
with the predicted profinite class equation of the completion.

Gamma = {(t_h + w, h)}: data from cryst_groups.json (cryst_data.py), primitive basis.

Three computations:
  brute(G, m)   : conjugacy classes of Gamma/mZ^n by brute force (orbits of conjugation by a
                  generating set, connected components). Uses only the group law.
  fast(G, m)    : classes coset by coset: in coset h, translations act by w -> w + (1-h)a, so
                  A-orbits = Q_h(m) = (Z/m)^n/(1-h)(Z/m)^n (via Smith normal form), then C_H(h)
                  acts affinely on Q_h(m): w -> c_k + k w,  c_k = t_k + k t_h - h t_k - t_h.
                  Term of the class of x = 1/|C(x)| = 1/(|Q_h(m)| * |Stab_{C_H(h)}(x)|).
  predict(G)    : profinite atoms: for h with det(1-h) != 0, Q_h = Z^n/(1-h)Z^n (no m),
                  c(x) = |det(1-h)| * |Stab_{C_H(h)}([x])| = |det(1-h)| * |C_Gamma(x)|.
Usage: cryst_verify.py [brute_max_m_2d] [brute_max_m_3d] [fast_max_m]
"""
import json, sys, os
from fractions import Fraction as Fr
from math import gcd, lcm
from collections import Counter
from itertools import product
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

HERE = os.path.dirname(os.path.abspath(__file__))


class SG:
    def __init__(self, r):
        self.name, self.number, self.n = r["name"], r["number"], r["dim"]
        self.H = [np.array(h, dtype=np.int64) for h in r["H"]]
        tf = [[Fr(a, b) for a, b in t] for t in r["t"]]
        self.D = lcm(*[x.denominator for t in tf for x in t], 1)
        self.T = [np.array([int(x * self.D) for x in t], dtype=np.int64) for t in tf]  # D*t_h
        self.key = {tuple(h.flatten()): i for i, h in enumerate(self.H)}
        self.N = len(self.H)
        n = self.n
        self.mul = np.array([[self.key[tuple((a @ b).flatten())] for b in self.H] for a in self.H])
        e = self.key[tuple(np.eye(n, dtype=np.int64).flatten())]
        self.e = e
        self.inv = [int(np.where(self.mul[i] == e)[0][0]) for i in range(self.N)]
        self.det1 = [int(round(np.linalg.det(np.eye(n) - h))) for h in self.H]
        self.symmorphic_here = all(not t.any() for t in self.T)

    def conj(self, k, h):
        return self.mul[self.mul[k, h], self.inv[k]]

    def hclasses(self):
        seen, cl = set(), []
        for h in range(self.N):
            if h in seen:
                continue
            c = {self.conj(k, h) for k in range(self.N)}
            seen |= c
            cl.append((h, sorted(c)))
        return cl

    def gens(self):
        g, sub = [], {self.e}
        for i in range(self.N):
            if i not in sub:
                g.append(i)
                # closure
                sub = {self.e}
                fr = [self.e]
                while fr:
                    nf = []
                    for a in fr:
                        for b in g:
                            c = self.mul[a, b]
                            if c not in sub:
                                sub.add(c); nf.append(c)
                    fr = nf
        return g

    def offset(self, k, h):
        """c_k (integral) with (t_k,k)(t_h + w,h)(t_k,k)^-1 = (t_h' + c + k w, h'), h' = khk^-1."""
        hp = self.conj(k, h)
        V = self.T[k] + self.H[k] @ self.T[h] - self.H[hp] @ self.T[k] - self.T[hp]
        assert not (V % self.D).any()
        return hp, V // self.D


def snf(M):
    """Smith normal form of small integer matrix: returns U, d with U M V = diag(d) (U unimodular)."""
    A = [list(map(int, row)) for row in M]
    n = len(A)
    U = [[int(i == j) for j in range(n)] for i in range(n)]
    V = [[int(i == j) for j in range(n)] for i in range(n)]

    def rowop(i, j, q):  # row_i -= q row_j
        for c in range(n):
            A[i][c] -= q * A[j][c]
            U[i][c] -= q * U[j][c]

    def colop(i, j, q):  # col_i -= q col_j
        for r in range(n):
            A[r][i] -= q * A[r][j]
            V[r][i] -= q * V[r][j]

    def swaprow(i, j):
        A[i], A[j] = A[j], A[i]; U[i], U[j] = U[j], U[i]

    def swapcol(i, j):
        for r in range(n):
            A[r][i], A[r][j] = A[r][j], A[r][i]
            V[r][i], V[r][j] = V[r][j], V[r][i]

    for t in range(n):
        while True:
            nz = [(abs(A[i][j]), i, j) for i in range(t, n) for j in range(t, n) if A[i][j]]
            if not nz:
                break
            _, i, j = min(nz)
            swaprow(t, i); swapcol(t, j)
            done = True
            for i in range(t + 1, n):
                q = A[i][t] // A[t][t]; rowop(i, t, q)
                if A[i][t]:
                    done = False
            for j in range(t + 1, n):
                q = A[t][j] // A[t][t]; colop(j, t, q)
                if A[t][j]:
                    done = False
            if done:
                bad = [(i, j) for i in range(t + 1, n) for j in range(t + 1, n) if A[i][j] % A[t][t]]
                if not bad:
                    break
                i, j = bad[0]
                rowop(t, i, -1)  # row_t += row_i
    d = [abs(A[i][i]) for i in range(n)]
    for i in range(n):
        if A[i][i] < 0:
            for c in range(n):
                U[i][c] = -U[i][c]
    Mn = np.array(M, dtype=np.int64)
    assert (np.array(U) @ Mn @ np.array(V) == np.diag(d)).all()
    return np.array(U, dtype=np.int64), d


def orbit_terms(G, h, cent, Ui, g, U, mod):
    """Orbits of C_H(h) (list cent) on Q = prod Z/g_i (labels q, w = Ui q).
    Returns list of (orbit size, stabiliser order, representative q)."""
    sizes = [int(x) for x in g]
    Qn = int(np.prod(sizes)) if sizes else 1
    grid = np.array(list(np.ndindex(*sizes)), dtype=np.int64).reshape(Qn, len(sizes))
    W = grid @ Ui.T  # integral representatives
    gv = np.array(sizes, dtype=np.int64)
    mult = np.cumprod([1] + sizes[::-1][:-1])[::-1]  # row-major index
    rows, cols = [], []
    for k in cent:
        hp, c = G.offset(k, h)
        assert hp == h
        Wk = (W @ G.H[k].T + c)
        if mod:
            Wk %= mod
        q = (Wk @ U.T) % gv
        idx = q @ mult
        rows.append(np.arange(Qn)); cols.append(idx)
    rows = np.concatenate(rows); cols = np.concatenate(cols)
    A = coo_matrix((np.ones(len(rows)), (rows, cols)), shape=(Qn, Qn))
    nc, lab = connected_components(A, directed=True, connection="weak")
    cnt = np.bincount(lab)
    out = []
    first = {}
    for i, l in enumerate(lab):
        if l not in first:
            first[l] = i
    for l in range(nc):
        o = int(cnt[l])
        out.append((o, len(cent) // o, tuple(grid[first[l]])))
    return Qn, out


def fast(G, m):
    """List of (term Fraction, h-class rep, det(1-h)) for the classes of Gamma/mZ^n."""
    res = []
    for h, cl in G.hclasses():
        cent = [k for k in range(G.N) if G.mul[k, h] == G.mul[h, k]]
        U, d = snf(np.eye(G.n, dtype=np.int64) - G.H[h])
        g = [gcd(di, m) for di in d]
        Ui = np.round(np.linalg.inv(U)).astype(np.int64)
        Qn, orbs = orbit_terms(G, h, cent, Ui, g, U, m)
        for o, st, q in orbs:
            res.append((Fr(1, Qn * st), h, G.det1[h]))
    return res


def predict(G):
    """Profinite atoms: list of (c(x), h, |C_Gamma(x)|, det) for positive-measure classes."""
    res = []
    for h, cl in G.hclasses():
        if G.det1[h] == 0:
            continue
        cent = [k for k in range(G.N) if G.mul[k, h] == G.mul[h, k]]
        U, d = snf(np.eye(G.n, dtype=np.int64) - G.H[h])
        assert int(np.prod(d)) == abs(G.det1[h])
        Ui = np.round(np.linalg.inv(U)).astype(np.int64)
        Qn, orbs = orbit_terms(G, h, cent, Ui, d, U, 0)
        for o, st, q in orbs:
            res.append((Qn * st, h, st, G.det1[h], max(d)))
    return res


def brute(G, m):
    """Classes of Gamma/mZ^n by brute force. Returns list of (term, h, det)."""
    n, N, D = G.n, G.N, G.D
    M = m ** n
    Wall = np.array(list(np.ndindex(*([m] * n))), dtype=np.int64).reshape(M, n)
    mult = np.array([m ** (n - 1 - i) for i in range(n)], dtype=np.int64)
    gens = [(G.T[k], k) for k in G.gens()]
    for i in range(n):  # unit translations
        e = np.zeros(n, dtype=np.int64); e[i] = D
        gens.append((e, G.e))
    rows, cols = [], []
    for hi in range(N):
        V = G.T[hi] + D * Wall
        for S, k in gens:
            hp = G.conj(k, hi)
            Vp = S + V @ G.H[k].T - S @ G.H[hp].T
            Wd = Vp - G.T[hp]
            assert not (Wd % D).any()
            Wp = (Wd // D) % m
            rows.append(hi * M + np.arange(M)); cols.append(hp * M + Wp @ mult)
    rows = np.concatenate(rows); cols = np.concatenate(cols)
    A = coo_matrix((np.ones(len(rows), dtype=np.int8), (rows, cols)), shape=(N * M, N * M))
    nc, lab = connected_components(A, directed=True, connection="weak")
    cnt = np.bincount(lab)
    hof = np.zeros(nc, dtype=np.int64)
    hof[lab] = np.repeat(np.arange(N), M)
    tot = N * M
    return [(Fr(int(cnt[l]), tot), int(hof[l]), G.det1[int(hof[l])]) for l in range(nc)]


def ms(terms):
    return Counter(t for t in terms)


def fmt_ms(c):
    """multiset of integers c(x) -> string like 4^2 8 16^3"""
    items = sorted(c.items())
    return " ".join(f"{k}" + (f"^{v}" if v > 1 else "") for k, v in items)


def main():
    bm2 = int(sys.argv[1]) if len(sys.argv) > 1 else 24
    bm3 = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    fm = int(sys.argv[3]) if len(sys.argv) > 3 else 24
    only = sys.argv[4].split(",") if len(sys.argv) > 4 else None
    data = json.load(open(os.path.join(HERE, "cryst_groups.json")))
    rows = []
    for r in data:
        G = SG(r)
        if only and f"{G.n}:{G.number}" not in only and G.name not in only:
            continue
        P = predict(G)
        atoms = Counter(p[0] for p in P)
        sigma = sum((Fr(1, p[0]) for p in P), Fr(0))
        n_good = sum(1 for d in G.det1 if d != 0)
        assert sigma == Fr(n_good, G.N), (G.name, sigma, n_good)
        E = lcm(*[p[4] for p in P], 1)  # exponent needed for stabilisation
        ok_brute, ok_fast, maxnull, firststab = True, True, {}, None
        for m in range(1, fm + 1):
            Fm = fast(G, m)
            assert sum(t for t, _, _ in Fm) == 1, (G.name, m)
            if m <= (bm2 if G.n == 2 else bm3):
                Bm = brute(G, m)
                assert sum(t for t, _, _ in Bm) == 1
                if ms((t, d != 0) for t, _, d in Bm) != ms((t, d != 0) for t, _, d in Fm):
                    ok_brute = False
                    print("BRUTE MISMATCH", G.name, m, flush=True)
            good = Counter(int(1 / t) for t, _, d in Fm if d != 0)
            stab = (good == atoms)
            if m % E == 0 and not stab:
                ok_fast = False
                print("STAB MISMATCH", G.name, m, good, atoms, flush=True)
            if stab and firststab is None:
                firststab = m
            nulls = [t for t, _, d in Fm if d == 0]
            maxnull[m] = max(nulls)
            nullmass = sum(nulls, Fr(0))
            if m == fm:
                assert nullmass == 1 - sigma, (G.name, nullmass)
        rows.append(dict(dim=G.n, number=G.number, name=G.name, order=G.N, D=G.D,
                         atoms=fmt_ms(atoms), nclasses=len(P), sigma=str(sigma), deficit=str(1 - sigma),
                         E=E, firststab=firststab, ok_brute=ok_brute, ok_fast=ok_fast,
                         maxnull_fm=str(maxnull[fm]), maxnull_12=str(maxnull.get(12)),
                         symm=G.symmorphic_here,
                         detail=[(int(p[0]), int(p[3]), int(p[2])) for p in P]))
        print(G.n, G.number, G.name, "|H|=", G.N, "atoms:", fmt_ms(atoms), "sigma=", sigma,
              "E=", E, "stab@", firststab, "brute ok" if ok_brute else "BRUTE FAIL",
              "maxnull(m=%d)=%s" % (fm, maxnull[fm]), flush=True)
    out = os.path.join(HERE, "cryst_results.json") if not only else os.path.join(HERE, "cryst_results_partial.json")
    json.dump(rows, open(out, "w"), indent=0)


if __name__ == "__main__":
    main()
