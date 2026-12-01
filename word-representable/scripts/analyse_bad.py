import os
import sys, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
from cert import *
from audit_nt import is_wr_compact
bad = json.load(open('conjP_bad_n10.json'))
reps = []
for e in bad:
    G = nx.Graph(e)
    if not any(nx.is_isomorphic(G, H) for H in reps): reps.append(G)
print(len(bad), 'embeddings ->', len(reps), 'graphs')
for G in reps:
    tri = sum(nx.triangles(G).values()) // 3
    k4 = any(is_clique(G, c) for c in cycles_upto(G, 4) if len(c) == 4)
    # minimal?
    minimal = all(is_wr_compact(G.subgraph([u for u in G if u != v]).copy()) for v in G)
    print('m', G.number_of_edges(), 'tri', tri, 'K4', k4, 'depth', depth(G), 'minimal', minimal,
          'deg', sorted(d for _, d in G.degree()), sorted(G.edges()))
json.dump([sorted(G.edges()) for G in reps], open('conjP_bad_n10_reps.json', 'w'))
