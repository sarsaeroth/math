"""Havel quasi-edge H0, Havel's H1, Aksenov-Mel'nikov H2, and TW1/TW2 (Borodin et al. 2014),
transcribed from the TikZ source fig-H1-H2.pgf of arXiv:1306.1477. Test word-representability."""
import sys, itertools
sys.path.insert(0, '.')
import networkx as nx
from audit_nt import is_wr_compact, three_colourable
H0_EDGES = [('a','b'),('a','c'),('b','c'),('a','d'),('d','e'),('d','f'),('e','f'),
            ('q','e'),('q','b'),('r','f'),('r','c')]          # u=q, v=r
HX_EDGES = [('a','b'),('a','c'),('b','c'),('Q','d'),('d','e'),('d','f'),('e','f'),
            ('q','e'),('q','b'),('r','f'),('r','c'),('Q','t1'),('t1','a'),('t1','e'),
            ('Q','t2'),('t2','a'),('t2','f')]
def gadget(edges, tag):
    return nx.relabel_nodes(nx.Graph(edges), {v: (tag, v) for v in nx.Graph(edges)})
def two_copies(edges):
    G = nx.union(gadget(edges, 1), gadget(edges, 2))
    q1, r1, q2, r2 = (1,'q'), (1,'r'), (2,'q'), (2,'r')
    G.add_edges_from([(r2, r1), (q2, q1), (r2, q1), (q2, r1)])
    return nx.convert_node_labels_to_integers(G)
def tri(G): return sum(nx.triangles(G).values()) // 3
def adj(G): return {v: set(G[v]) for v in G}
# quasi-edge property check: in every 3-colouring of H0, u and v differ
H0 = nx.Graph(H0_EDGES); H0q = H0.copy(); H0q = nx.contracted_nodes(H0q, 'q', 'r', self_loops=False)
print('H0: n', H0.number_of_nodes(), 'tri', tri(H0), '| u=v forced impossible (quasi-edge):', not three_colourable(adj(H0q)))
for name, G in (('H1 (Havel)', two_copies(H0_EDGES)), ('H2 (Aksenov-Melnikov)', two_copies(HX_EDGES))):
    print(name, 'n', G.number_of_nodes(), 'm', G.number_of_edges(), 'planar', nx.check_planarity(G)[0],
          'triangles', tri(G), '3-col', three_colourable(adj(G)), 'WR', is_wr_compact(G))
# TW1 / TW2 from TW graphs
exec(open('tw_family.py').read().split('for G in allg:')[0].replace('NMAX = int(sys.argv[1])', 'NMAX = 13'))
def replace(G, edges_to_replace):
    H = G.copy(); k = 0
    for x, y in edges_to_replace:
        H.remove_edge(x, y); k += 1
        g = gadget(H0_EDGES, ('h', k)); H = nx.union(H, g)
        H = nx.contracted_nodes(H, x, (('h', k), 'q'), self_loops=False)
        H = nx.contracted_nodes(H, y, (('h', k), 'r'), self_loops=False)
    return nx.convert_node_labels_to_integers(nx.Graph(H))
res = []
for G in allg:
    D = diamond_edges(G)
    for e in D:
        H = replace(G, [e]); res.append(('TW1', G.number_of_nodes(), H))
    for e, f in itertools.combinations(D, 2):
        if set(e) & set(f): continue
        H = replace(G, [e, f]); res.append(('TW2', G.number_of_nodes(), H))
seen = []
for name, base, H in res:
    if any(nx.is_isomorphic(H, K) for K in seen): continue
    seen.append(H)
    print(name, 'from TW on', base, '| n', H.number_of_nodes(), 'planar', nx.check_planarity(H)[0], 'tri', tri(H),
          '3-col', three_colourable(adj(H)), 'WR', is_wr_compact(H))
