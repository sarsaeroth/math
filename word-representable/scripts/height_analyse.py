import sys, json, itertools
sys.path.insert(0, '.')
import networkx as nx
from pysat.solvers import Minisat22

def min_height(G, kmax=8):
    V = list(G); idx = {v: i for i, v in enumerate(V)}; n = len(V)
    adj = {i: {idx[u] for u in G[V[i]]} for i in range(n)}
    # all simple paths with 4..k vertices whose ends are adjacent and which are not transitive
    for k in range(4, kmax + 1):
        x = lambda v, c: 1 + v * k + c
        s = Minisat22()
        for v in range(n):
            s.add_clause([x(v, c) for c in range(k)])
            for u in adj[v]:
                if u > v:
                    for c in range(k): s.add_clause([-x(v, c), -x(u, c)])
        # forbid strictly increasing colours along a non-transitive path with closing arc
        def paths(p):
            if len(p) >= 4 and p[-1] in adj[p[0]]:
                yield p
            if len(p) < k:
                for w in adj[p[-1]]:
                    if w not in p: yield from paths(p + [w])
        for v in range(n):
            for p in paths([v]):
                if all(p[j] in adj[p[i]] for i in range(len(p)) for j in range(i + 1, len(p))): continue
                L = len(p)
                for cols in itertools.combinations(range(k), L):
                    s.add_clause([-x(w, c) for w, c in zip(p, cols)])
        ok = s.solve(); s.delete()
        if ok: return k
    return None

for tag in sys.argv[1:]:
    for e in json.load(open(f'four/height4_fail_{tag}.json')):
        G = nx.Graph(e)
        t = sum(nx.triangles(G).values()) // 3
        k4 = any(len(c) >= 4 for c in nx.find_cliques(G))
        degs = sorted(d for _, d in G.degree())
        print(tag, 'n', G.number_of_nodes(), 'm', G.number_of_edges(), 'triangles', t, 'K4', k4, 'min height', min_height(G), 'degs', degs)
