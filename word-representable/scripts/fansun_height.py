import os
"""Claim tested: word-representable planar graphs have semi-transitive height <= 5.
Candidates: vertex-deleted and edge-deleted subgraphs of the fan-sun graphs G_j (rigid, charge rank <= 2)."""
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
from fansun import fansun
from height import min_height
for j in range(2, int(sys.argv[1]) + 1):
    G = fansun(j); hs = {}
    for v in G:
        H = G.subgraph([u for u in G if u != v]).copy(); hs[('v', v)] = min_height(H)
    for e in G.edges():
        H = G.copy(); H.remove_edge(*e); hs[('e', e)] = min_height(H)
    vals = sorted(set(x for x in hs.values() if x is not None))
    print('j', j, 'heights of G_j - v and G_j - e:', vals, 'non-WR deletions:', sum(1 for x in hs.values() if x is None),
          'max attained by', [k for k, x in hs.items() if x == max(vals)][:6], flush=True)
