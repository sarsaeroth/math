"""Thomas-Walls graphs: from K4 by diamond expansions (Ore composition with K4 at a diamond edge).
Diamond edge = edge in exactly two triangles. Test WR of every TW graph up to NMAX vertices."""
import sys, itertools
sys.path.insert(0, '.')
import networkx as nx
from audit_nt import is_wr_compact
NMAX = int(sys.argv[1])
def diamond_edges(G):
    return [(u, v) for u, v in G.edges() if len(set(G[u]) & set(G[v])) == 2]
def expansions(G):
    n = max(G) + 1
    for x, y in diamond_edges(G):
        H0 = G.copy(); H0.remove_edge(x, y)
        a, b, c = n, n + 1, n + 2
        for S in ([a], [b], [c], [a, b], [a, c], [b, c]):   # z1 gets S, z2 gets the rest
            H = H0.copy(); H.add_edges_from([(a, b), (a, c), (b, c)])
            H.add_edges_from((x, s) for s in S)
            H.add_edges_from((y, s) for s in (a, b, c) if s not in S)
            yield H
level = [nx.complete_graph(4)]
allg = list(level)
while True:
    nxt = []
    for G in level:
        for H in expansions(G):
            if H.number_of_nodes() > NMAX: continue
            if not nx.check_planarity(H)[0]: continue
            if any(nx.is_isomorphic(H, K) for K in nxt): continue
            nxt.append(H)
    if not nxt: break
    allg += nxt; level = nxt
for G in allg:
    t = sum(nx.triangles(G).values()) // 3
    print('n', G.number_of_nodes(), 'm', G.number_of_edges(), 'triangles', t, 'WR', is_wr_compact(G))
