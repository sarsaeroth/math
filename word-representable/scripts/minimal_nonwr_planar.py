"""Enumerate induced-minimal non-word-representable (non-WR) planar graphs.

A graph is WR iff it has a semi-transitive orientation (Halldorsson-Kitaev-Pyatkin).
SAT model: a linear order (x[u,v] = "u before v", transitive) induces an acyclic
orientation; for every simple path v1..vk (k>=4) with v1~vk whose vertex set is
not a clique, forbid "path fully forward" (that would be a shortcut).

Generation: WR planar graphs form a hereditary class. Every minimal non-WR graph
G is 2-connected and G-v is a connected WR planar graph, so level n is obtained by
adding one vertex (all neighbourhoods) to connected WR planar graphs on n-1
vertices. Non-WR extensions all of whose vertex-deletions are WR are minimal.

Usage: python minimal_nonwr_planar.py NMAX OUTDIR
"""
import sys, json, itertools, os
from multiprocessing import Pool
import networkx as nx
from pysat.solvers import Minisat22


def three_colourable(G):
    order = sorted(G, key=lambda v: -G.degree(v))
    col = {}
    def bt(i):
        if i == len(order):
            return True
        v = order[i]
        used = {col[u] for u in G[v] if u in col}
        for c in range(3):
            if c not in used:
                col[v] = c
                if bt(i + 1):
                    return True
                del col[v]
        return False
    return bt(0)


def is_wr(G):
    if three_colourable(G):
        return True
    nodes = list(G)
    idx = {v: i for i, v in enumerate(nodes)}
    n = len(nodes)
    var = {}
    def x(u, v):  # literal: u before v
        a, b = idx[u], idx[v]
        if a < b:
            return var.setdefault((a, b), len(var) + 1)
        return -var.setdefault((b, a), len(var) + 1)
    s = Minisat22()
    for a, b, c in itertools.permutations(nodes, 3):
        s.add_clause([-x(a, b), -x(b, c), x(a, c)])
    for a, b in G.edges():
        for src, dst in ((a, b), (b, a)):
            for p in nx.all_simple_paths(G, src, dst):
                if len(p) < 4:
                    continue
                S = p
                if all(G.has_edge(S[i], S[j]) for i in range(len(S)) for j in range(i + 1, len(S))):
                    continue
                s.add_clause([x(p[i + 1], p[i]) for i in range(len(p) - 1)])
    ok = s.solve()
    s.delete()
    return ok


def is_near_triangulation(G):
    n, m = G.number_of_nodes(), G.number_of_edges()
    L = 3 * n - 3 - m
    if L < 3 or L > n:
        return False
    for S in itertools.combinations(G, L):
        H = G.copy()
        H.add_edges_from(('apex', s) for s in S)
        if nx.check_planarity(H)[0]:
            return True
    return False


def canon_key(G):
    return nx.weisfeiler_lehman_graph_hash(G, iterations=4)


def extend(args):
    """All connected planar one-vertex extensions of base graph (edge list)."""
    n, edges = args
    G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(edges)
    out = []
    for r in range(1, n + 1):
        for nb in itertools.combinations(range(n), r):
            H = G.copy(); H.add_node(n); H.add_edges_from((n, u) for u in nb)
            if nx.check_planarity(H)[0]:
                out.append(sorted(H.edges()))
    return out


def classify(args):
    n, edges = args
    H = nx.Graph(); H.add_nodes_from(range(n)); H.add_edges_from(edges)
    if is_wr(H):
        return ('wr', edges)
    for v in range(n):
        K = H.copy(); K.remove_node(v)
        if nx.is_connected(K) and not is_wr(K):
            return ('nonmin', edges)
        if not nx.is_connected(K):
            # components WR-ness: non-WR component => not minimal
            for c in nx.connected_components(K):
                if not is_wr(K.subgraph(c).copy()):
                    return ('nonmin', edges)
    return ('min', edges)


def dedupe(edge_lists, n):
    buckets = {}
    reps = []
    for e in edge_lists:
        G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(e)
        k = canon_key(G)
        lst = buckets.setdefault(k, [])
        if any(nx.is_isomorphic(G, R) for R in lst):
            continue
        lst.append(G)
        reps.append(sorted(G.edges()))
    return reps


def main():
    nmax, outdir = int(sys.argv[1]), sys.argv[2]
    os.makedirs(outdir, exist_ok=True)
    level = [[]]  # n=1: single vertex
    summary = {}
    with Pool(12) as pool:
        for n in range(2, nmax + 1):
            cands = []
            for chunk in pool.imap_unordered(extend, [(n - 1, e) for e in level], chunksize=8):
                cands.extend(chunk)
            cands = dedupe(cands, n)
            res = pool.map(classify, [(n, e) for e in cands], chunksize=16)
            level = [e for t, e in res if t == 'wr']
            minimal = [e for t, e in res if t == 'min']
            info = []
            for e in minimal:
                G = nx.Graph(); G.add_edges_from(e)
                info.append({'edges': e, 'm': len(e),
                             'degrees': sorted(d for _, d in G.degree()),
                             'near_triangulation': is_near_triangulation(G),
                             'triangles': sum(nx.triangles(G).values()) // 3,
                             'K4': any(len(c) >= 4 for c in nx.find_cliques(G)),
                             'three_connected': nx.node_connectivity(G) >= 3})
            summary[n] = {'connected_planar': len(cands), 'wr': len(level),
                          'minimal_nonwr': len(minimal),
                          'minimal_near_tri': sum(i['near_triangulation'] for i in info)}
            print(n, summary[n], flush=True)
            json.dump(info, open(f'{outdir}/minimal_n{n}.json', 'w'))
            json.dump(summary, open(f'{outdir}/summary.json', 'w'), indent=1)


if __name__ == '__main__':
    main()
