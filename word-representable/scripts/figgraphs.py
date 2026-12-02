import json, math, itertools, sys
import networkx as nx
sys.path.insert(0, '.')
from minimal_nonwr_planar import is_wr, is_near_triangulation
D = json.load(open('fig_page1.json'))
nodes = [((a+c)/2, (b+d)/2) for a,b,c,d in D['nodes'] if c-a < 6]
# dedupe nodes
uniq = []
for p in nodes:
    if all(math.dist(p,q) > 1.0 for q in uniq): uniq.append(p)
nodes = uniq
G = nx.Graph(); G.add_nodes_from(range(len(nodes)))
def on_seg(p, a, b, tol=1.2):
    ax, ay = a; bx, by = b; px, py = p
    L = math.dist(a, b)
    if L < 1e-6: return None
    t = ((px-ax)*(bx-ax)+(py-ay)*(by-ay))/L**2
    if t < -2.5/L or t > 1+2.5/L: return None
    d = abs((bx-ax)*(ay-py)-(ax-px)*(by-ay))/L
    return t if d < tol else None
short = 0
for x0,y0,x1,y1 in D['segs']:
    a, b = (x0,y0), (x1,y1)
    if math.dist(a,b) < 4: short += 1; continue   # dotted pieces
    hits = sorted((t, i) for i,p in enumerate(nodes) if (t := on_seg(p,a,b)) is not None)
    if len(hits) < 2: continue
    for (t1,i),(t2,j) in zip(hits, hits[1:]): G.add_edge(i,j)
caps = [w for w in D['words'] if w[4] in ('A','A′','A′′','A′′′','B','B′','B′′','C','C′','D','E','F','G','H')]
labels = [w for w in D['words'] if w[4].isdigit()]
res = {}
for comp in nx.connected_components(G):
    if len(comp) < 4: continue
    cx = sum(nodes[i][0] for i in comp)/len(comp); maxy = max(nodes[i][1] for i in comp)
    cap = min(caps, key=lambda w: abs((w[0]+w[2])/2-cx) + 3*abs(w[1]-maxy)) if caps else None
    H = G.subgraph(comp).copy()
    name = cap[4] if cap and abs((cap[0]+cap[2])/2-cx) < 60 and 0 < cap[1]-maxy < 60 else f'?@{cx:.0f},{maxy:.0f}'
    res[name] = H
out = {}
for name in sorted(res):
    H = nx.convert_node_labels_to_integers(res[name])
    wr = is_wr(H)
    minimal = (not wr) and all(is_wr(H.subgraph(set(H)-{v}).copy()) for v in H)
    nt = is_near_triangulation(H)
    print(f'{name:6s} n={H.number_of_nodes()} m={H.number_of_edges()} WR={wr} minimal_nonWR={minimal} nearTri={nt} planar={nx.check_planarity(H)[0]}')
    out[name] = sorted(H.edges())
json.dump(out, open('roy_figure_graphs.json','w'))
