import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx, collections
from networkx.generators.atlas import graph_atlas_g
from cert import *
from audit_nt import is_wr_compact
tab = collections.Counter(); ex = []
for G in graph_atlas_g():
    n = G.number_of_nodes()
    if n < 6 or not nx.is_connected(G): continue
    wr = is_wr_compact(G); pc = parity_certificate(G)
    pl = nx.check_planarity(G)[0]
    tab[n, 'planar' if pl else 'nonplanar', 'WR' if wr else 'nonWR', 'cert' if pc else 'nocert'] += 1
    if not wr and not pc: ex.append((sorted(G.edges()), pl, depth(G)))
for k in sorted(tab): print(k, tab[k])
for e in ex: print(e)
