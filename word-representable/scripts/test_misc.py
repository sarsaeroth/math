import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
from cert import *
from audit_nt import is_wr_compact
tests = {'grotzsch': nx.mycielski_graph(4), 'petersen': nx.petersen_graph(), 'chvatal': nx.chvatal_graph(),
         'K33': nx.complete_bipartite_graph(3,3), 'icosa': nx.icosahedral_graph(), 'octa': nx.octahedral_graph(),
         'dodeca': nx.dodecahedral_graph(), 'clebsch5': nx.complement(nx.petersen_graph()),
         'prismC5bar': nx.complement(nx.cycle_graph(7)), 'C5xK2': nx.cartesian_product(nx.cycle_graph(5), nx.path_graph(2))}
for k, G in tests.items():
    G = nx.convert_node_labels_to_integers(G)
    print(k, G.number_of_nodes(), 'WR', is_wr_compact(G), 'cert', parity_certificate(G), 'depth', depth(G, 6))
