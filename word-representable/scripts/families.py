"""Build small members of Roy's infinite families from the figure: each dotted chain between
nodes a,b is replaced by (i) identification a=b, (ii) edge ab, (iii) path a-x-b with x joined
to every common neighbour of a and b (fan reading). Test against computed minimal graphs."""
import json, math, sys, itertools
import networkx as nx
sys.path.insert(0, '.')
from minimal_nonwr_planar import is_wr, is_near_triangulation
exec(open('figgraphs.py').read().split("caps =")[0])   # rebuild G, nodes, on_seg
import pymupdf
_p = pymupdf.open('../refs/roy-adma2026-slides.pdf')[1]
chains = []
for dr in _p.get_drawings():
    if dr.get('dashes') and dr['dashes'] not in ('[] 0', ''):
        for it in dr['items']:
            if it[0] == 'l':
                a = (it[1].x, it[1].y); b = (it[2].x, it[2].y)
                na = min(range(len(nodes)), key=lambda i: math.dist(nodes[i], a))
                nb = min(range(len(nodes)), key=lambda i: math.dist(nodes[i], b))
                chains.append((na, nb))
for a, b in chains:
    if G.has_edge(a, b): G.remove_edge(a, b)
print('dotted chains (node pairs):', chains)
fam = {}
for comp in nx.connected_components(G):
    if len(comp) < 4: continue
    cs = [c for c in chains if c[0] in comp]
    if not cs: continue
    base = G.subgraph(comp).copy()
    variants = []
    for choice in itertools.product(range(4), repeat=len(cs)):
        H = base.copy(); tag = []
        for (a, b), ch in zip(cs, choice):
            common = set(base[a]) & set(base[b])
            if ch == 0: H = nx.contracted_nodes(H, a, b, self_loops=False); tag.append('id')
            elif ch == 1: H.add_edge(a, b); tag.append('edge')
            else:
                k = ch - 1; prev = a
                for t in range(k):
                    x = ('x', a, b, t); H.add_edge(prev, x); H.add_edges_from((x, c) for c in common); prev = x
                H.add_edge(prev, b); tag.append(f'path{k}')
        H = nx.Graph(H)
        variants.append(('/'.join(tag), nx.convert_node_labels_to_integers(H)))
    fam[len(comp)] = variants
mins = {n: [nx.Graph(g['edges']) for g in json.load(open(f'out/minimal_n{n}.json'))] for n in (7, 8)}
import os
if os.path.exists('out9/minimal_n9.json'):
    mins[9] = [nx.Graph(g['edges']) for g in json.load(open('out9/minimal_n9.json'))]
for size, vs in fam.items():
    for tag, H in vs:
        n = H.number_of_nodes()
        hits = [i for i, M in enumerate(mins.get(n, [])) if nx.is_isomorphic(H, M)]
        print(f'family drawn with {size} nodes, {tag}: n={n} m={H.number_of_edges()} WR={is_wr(H)} NT={is_near_triangulation(H)} matches computed minimal idx {hits}')
