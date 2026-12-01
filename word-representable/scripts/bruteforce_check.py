"""Independent check: brute-force all orientations, test acyclic + shortcut-free directly."""
import sys, json, itertools
import networkx as nx
sys.path.insert(0, '.')
from minimal_nonwr_planar import is_wr

def brute_wr(G):
    E = list(G.edges())
    for bits in range(1 << len(E)):
        D = nx.DiGraph(); D.add_nodes_from(G)
        D.add_edges_from((a, b) if bits >> i & 1 else (b, a) for i, (a, b) in enumerate(E))
        if not nx.is_directed_acyclic_graph(D): continue
        ok = True
        for u, v in D.edges():
            for p in nx.all_simple_paths(D, u, v):
                if len(p) >= 4 and not all(D.has_edge(p[i], p[j]) for i in range(len(p)) for j in range(i+1, len(p))):
                    ok = False; break
            if not ok: break
        if ok: return True
    return False

bad = 0; tot = 0
# all graphs on <=7 vertices from atlas, connected planar
for G in nx.graph_atlas_g()[1:]:
    if G.number_of_nodes() < 4 or not nx.is_connected(G) or not nx.check_planarity(G)[0]: continue
    if G.number_of_nodes() == 7 and G.number_of_edges() > 13 and is_wr(G): continue  # brute force too slow for dense WR; check all non-WR claims
    tot += 1
    if brute_wr(G) != is_wr(G): bad += 1; print('MISMATCH', G.edges())
print('checked', tot, 'mismatches', bad)
for n in (7, 8):
    for g in json.load(open(f'out/minimal_n{n}.json')):
        G = nx.Graph(g['edges']); assert not brute_wr(G), g
print('all minimal n=7,8 confirmed non-WR by brute force')
