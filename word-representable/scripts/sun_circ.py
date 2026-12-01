"""Semi-transitive orientations of the 3-sun and the circulation around its outer hexagon."""
import itertools, networkx as nx
a, b, c, z, x, y = 'a', 'b', 'c', "z'", "x'", "y'"   # central abc; ears abz', bcx', cay'
S = nx.Graph([(a,b),(b,c),(c,a),(a,z),(b,z),(b,x),(c,x),(c,y),(a,y)])
hexagon = [a, z, b, x, c, y]
E = list(S.edges())
def semi_transitive(D):
    if not nx.is_directed_acyclic_graph(D): return False
    for u, v in D.edges():
        for p in nx.all_simple_paths(D, u, v):
            if len(p) >= 4 and not all(D.has_edge(p[i], p[j]) for i in range(len(p)) for j in range(i+1, len(p))):
                return False
    return True
from collections import Counter
cnt = Counter(); examples = {}
for bits in range(1 << len(E)):
    D = nx.DiGraph([(u, v) if bits >> i & 1 else (v, u) for i, (u, v) in enumerate(E)])
    if not semi_transitive(D): continue
    circ = sum(1 if D.has_edge(hexagon[i], hexagon[(i+1) % 6]) else -1 for i in range(6))
    cnt[circ] += 1; examples.setdefault(circ, sorted(D.edges()))
print('semi-transitive orientations of the 3-sun by hexagon circulation:', dict(sorted(cnt.items())))
print('example with circulation 0:', examples.get(0))
