"""Check of Corollary: planar G with 4 triangles, not 3-colourable: WR <=> triangles do not form a 3-sun."""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
from audit_nt import is_wr_compact, three_colourable
from four_triangles import parse, triangles
from quad4 import config
tally = {}
for line in sys.stdin:
    adj = parse(line)
    if triangles(adj) != 4 or three_colourable(adj): continue
    G = nx.Graph([(u, v) for u in adj for v in adj[u] if u < v])
    k = (config(adj) == '3-sun', is_wr_compact(G))
    tally[k] = tally.get(k, 0) + 1
print(sys.argv[1], {f'sun={a} WR={b}': c for (a, b), c in tally.items()})
