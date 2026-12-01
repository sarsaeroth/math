import json, sys
import networkx as nx
sys.path.insert(0,'.')
roy = {k: nx.Graph(v) for k, v in json.load(open('roy_figure_graphs.json')).items() if not k.startswith('?')}
def W(n):  # wheel with rim n
    G = nx.cycle_graph(n); G.add_edges_from((n, i) for i in range(n)); return G
for n in (7, 8):
    for idx, g in enumerate(json.load(open(f'out/minimal_n{n}.json'))):
        H = nx.Graph(g['edges'])
        match = [k for k, R in roy.items() if nx.is_isomorphic(H, R)]
        if nx.is_isomorphic(H, W(n-1)): match.append(f'W{n-1}')
        print(n, idx, 'NT' if g['near_triangulation'] else '--', 'tri', g['triangles'], 'K4', g['K4'], '->', match or 'NOT IN FINITE LIST')
