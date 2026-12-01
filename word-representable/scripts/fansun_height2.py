import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
from fansun import fansun
from height import min_height
for j in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    G = fansun(j)
    H1 = G.copy(); H1.remove_edge(0, 1)
    H2 = G.subgraph([u for u in G if u != 1]).copy()
    print('j', j, 'n', G.number_of_nodes(), 'height(G_j - h r0) =', min_height(H1), ' height(G_j - r0) =', min_height(H2), flush=True)
