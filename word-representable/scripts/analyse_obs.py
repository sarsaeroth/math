import sys, json, itertools, glob
sys.path.insert(0, '.')
import networkx as nx
from audit_nt import three_colourable
obs = [('O7', nx.Graph([[0,1],[0,2],[0,4],[0,5],[1,3],[1,4],[1,5],[2,5],[2,6],[3,5],[3,6],[4,6]])),
       ('O9', nx.Graph([[0,1],[0,2],[0,5],[0,6],[0,8],[1,3],[1,5],[1,8],[2,4],[2,5],[3,4],[3,5],[3,7],[4,6],[6,7],[7,8]]))]
for f in sorted(glob.glob('four/four_tri_n1[0-9].json')):
    d = json.load(open(f))
    for i, g in enumerate(d['minimal']): obs.append((f"O{d['n']}{'abcdefgh'[i]}", nx.Graph(g['edges'])))
def config(G):
    T = [frozenset(c) for c in nx.enumerate_all_cliques(G) if len(c) == 3]
    edge_share = sum(1 for a, b in itertools.combinations(T, 2) if len(a & b) == 2)
    # 3-sun: one triangle sharing an edge with each of the other three, others pairwise share exactly 1 vertex
    sun = any(all(len(t & s) == 2 for s in T if s != t) for t in T)
    return T, edge_share, sun
def critical(G):
    return (not three_colourable({v: set(G[v]) for v in G})) and all(
        three_colourable({v: set(H[v]) for v in H}) for H in (nx.restricted_view(G, [], [e]) for e in G.edges()))
for name, G in obs:
    T, es, sun = config(G)
    emb = nx.check_planarity(G)[1]
    faces = set()
    for u, v in emb.edges():
        faces.add(frozenset(emb.traverse_face(u, v)))
    fl = sorted(len(f) for f in faces)
    print(f"{name}: n={G.number_of_nodes()} m={G.number_of_edges()} 4-critical={critical(G)} 3-sun={sun} "
          f"edge-sharing triangle pairs={es} faces={fl} 3-conn={nx.node_connectivity(G)>=3} degrees={sorted(d for _,d in G.degree())}")
