"""Circulation certificates for non-word-representability.

A semi-transitive orientation w (w(u,v)=+1 if u->v, antisymmetric) satisfies, for every cycle C on k vertices:
  V(C) not a clique  =>  |w(C)| <= k-4   (k>=4)      [w(C)=+-k: directed cycle; +-(k-2): shortcut]
  V(C) a clique      =>  |w(C)| <= k-2.
In particular w(C)=0 for every non-clique 4-cycle (induced or not).

parity_certificate(G): True iff there is NO integer 1-cochain, odd on every edge, vanishing on all non-clique
  4-cycles; equivalently some integer cycle z with odd coefficient sum has a nonzero multiple in the Z-span of
  the non-clique 4-cycles.  True => G is not word-representable (Theorem A of REPORT.md).
depth(G, Lmax): least L such that no orientation avoids all directed cycles and shortcuts on <= L vertices
  (None if feasible at Lmax).
"""
import itertools, sys, os
import networkx as nx
from pysat.solvers import Minisat22


def cycles_upto(G, L):
    """All simple cycles with <= L vertices, each once, as vertex tuples."""
    out = []
    nodes = sorted(G)
    def ext(path, start):
        last = path[-1]
        for w in G[last]:
            if w == start and len(path) >= 3:
                if path[1] < path[-1]:
                    out.append(tuple(path))
            elif w > start and w not in path and len(path) < L:
                path.append(w); ext(path, start); path.pop()
    for s in nodes:
        ext([s], s)
    return out


def is_clique(G, S):
    return all(G.has_edge(a, b) for a, b in itertools.combinations(S, 2))


def nonclique4(G):
    return [c for c in cycles_upto(G, 4) if len(c) == 4 and not is_clique(G, c)]


def chain(cyc, eidx):
    v = [0] * len(eidx)
    k = len(cyc)
    for i in range(k):
        a, b = cyc[i], cyc[(i + 1) % k]
        if (a, b) in eidx: v[eidx[a, b]] += 1
        else: v[eidx[b, a]] -= 1
    return v


def kernel_lattice(M, ncols):
    """Basis of {x in Z^ncols : Mx=0} (a saturated lattice), by unimodular column operations."""
    A = [row[:] for row in M]
    U = [[int(i == j) for j in range(ncols)] for i in range(ncols)]
    def colop(j, k, q):      # col_j -= q*col_k
        for r in A: r[j] -= q * r[k]
        for r in U: r[j] -= q * r[k]
    def swap(j, k):
        for r in A: r[j], r[k] = r[k], r[j]
        for r in U: r[j], r[k] = r[k], r[j]
    piv = 0
    for r in range(len(A)):
        while True:
            nz = [j for j in range(piv, ncols) if A[r][j] != 0]
            if len(nz) <= 1: break
            j0 = min(nz, key=lambda j: abs(A[r][j]))
            for j in nz:
                if j != j0: colop(j, j0, A[r][j] // A[r][j0])
        nz = [j for j in range(piv, ncols) if A[r][j] != 0]
        if nz:
            swap(piv, nz[0]); piv += 1
            if piv == ncols: break
    return [[U[i][j] for i in range(ncols)] for j in range(piv, ncols)]


def in_span_f2(vecs, target):
    rows = [sum((x & 1) << i for i, x in enumerate(v)) for v in vecs]
    t = sum((x & 1) << i for i, x in enumerate(target))
    basis = []
    for r in rows:
        for b in basis: r = min(r, r ^ b)
        if r: basis.append(r)
    for b in basis: t = min(t, t ^ b)
    return t == 0


def parity_certificate(G, cycles=None):
    E = [tuple(sorted(e)) for e in G.edges()]
    eidx = {e: i for i, e in enumerate(E)}
    C4 = nonclique4(G) if cycles is None else cycles
    if not C4: return False
    M = [chain(c, eidx) for c in C4]
    K = kernel_lattice(M, len(E))
    return not in_span_f2(K, [1] * len(E))


def feasible(G, L):
    """Is there an orientation with no directed cycle and no shortcut supported on a cycle of <= L vertices?"""
    E = [tuple(sorted(e)) for e in G.edges()]
    eidx = {e: i + 1 for i, e in enumerate(E)}
    def lit(a, b): return eidx[a, b] if (a, b) in eidx else -eidx[b, a]
    s = Minisat22()
    for cyc in cycles_upto(G, L):
        k = len(cyc)
        f = [lit(cyc[i], cyc[(i + 1) % k]) for i in range(k)]
        s.add_clause([-x for x in f]); s.add_clause(f)
        if k >= 4 and not is_clique(G, cyc):
            for i in range(k):
                s.add_clause([-x if j != i else x for j, x in enumerate(f)])
                s.add_clause([x if j != i else -x for j, x in enumerate(f)])
    ok = s.solve(); s.delete()
    return ok


def depth(G, Lmax=None):
    Lmax = Lmax or G.number_of_nodes()
    for L in range(3, Lmax + 1):
        if not feasible(G, L): return L
    return None


def charge_rank(G):
    """rank of Hom(Z1/Z4, Z) = b1(G) - rank(span of non-clique 4-cycles)."""
    E = [tuple(sorted(e)) for e in G.edges()]; eidx = {e: i for i, e in enumerate(E)}
    M = [chain(c, eidx) for c in nonclique4(G)]
    rk = len(E) - len(kernel_lattice(M, len(E))) if M else 0
    return len(E) - (G.number_of_nodes() - 1) - rk
