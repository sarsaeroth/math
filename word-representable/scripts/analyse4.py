import sys, os, json, itertools
sys.path.insert(0, '.')
import networkx as nx
from audit_nt import is_wr_compact, three_colourable

def tris(G): return sorted(tuple(sorted(c)) for c in nx.enumerate_all_cliques(G) if len(c) == 3)
def critical4(G):
    adj = lambda H: {v: set(H[v]) for v in H}
    if three_colourable(adj(G)): return False
    return all(three_colourable(adj(nx.Graph([e for e in G.edges() if e != f]) if True else None)) or False
               for f in G.edges()) if False else all(
               three_colourable({v: set(H[v]) for v in H}) for H in
               (nx.restricted_view(G, [], [f]) for f in G.edges()))
O7 = nx.Graph([[0,1],[0,2],[0,4],[0,5],[1,3],[1,4],[1,5],[2,5],[2,6],[3,5],[3,6],[4,6]])
O9 = nx.Graph([[0,1],[0,2],[0,5],[0,6],[0,8],[1,3],[1,5],[1,8],[2,4],[2,5],[3,4],[3,5],[3,7],[4,6],[6,7],[7,8]])
for name, G in (('O7', O7), ('O9', O9)):
    T = tris(G)
    shared = [(a, b, len(set(a) & set(b))) for a, b in itertools.combinations(T, 2)]
    ok, emb = nx.check_planarity(G)
    faces = set()
    for u, v in emb.edges():
        f = tuple(emb.traverse_face(u, v)); faces.add(frozenset(f) if len(f) else None)
    fl = sorted(len(f) for f in faces)
    print(name, 'n', G.number_of_nodes(), 'm', G.number_of_edges(), 'triangles', T)
    print('   triangle overlaps (pair, #shared vertices):', [(s) for *_, s in shared])
    print('   4-critical:', critical4(G), ' 4-Ore edge bound (5n-2)/3 =', (5*G.number_of_nodes()-2)/3, ' face lengths:', fl, ' 3-connected:', nx.node_connectivity(G) >= 3)
    print('   degrees:', dict(G.degree()))
