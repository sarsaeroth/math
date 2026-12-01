import os
"""Fan-sun family G_j (REPORT.md section 4.5): hub h, rim path r_0..r_{2j+1}, fan triangles h r_i r_{i+1},
ears e_i on r_i r_{i+1} for odd i, ear path e_1 e_3 ... e_{2j-1}, closing vertex c ~ r_0, r_{2j+1}, e_1.
Claims tested: non-WR; induced-minimal; depth = j+3; parity certificate only for j = 1; charge rank 1 (0 for j=1)."""
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
from cert import *
from audit_nt import is_wr_compact

def fansun(j):
    G = nx.Graph(); r = [f'r{i}' for i in range(2 * j + 2)]
    for i in range(2 * j + 2): G.add_edge('h', r[i])
    for i in range(2 * j + 1): G.add_edge(r[i], r[i + 1])
    ears = []
    for i in range(1, 2 * j, 2):
        e = f'e{i}'; ears.append(e); G.add_edges_from([(e, r[i]), (e, r[i + 1])])
    for a, b in zip(ears, ears[1:]): G.add_edge(a, b)
    G.add_edges_from([('c', r[0]), ('c', r[-1]), ('c', ears[0])])
    return nx.convert_node_labels_to_integers(G)

if __name__ == '__main__':
    for j in range(1, int(sys.argv[1]) + 1):
        G = fansun(j); n = G.number_of_nodes()
        assert nx.check_planarity(G)[0] and n == 3 * j + 4 and G.number_of_edges() == 7 * j + 5
        wr = is_wr_compact(G)
        minimal = all(is_wr_compact(G.subgraph([u for u in G if u != v]).copy()) for v in G)
        print('j', j, 'n', n, 'triangles', sum(nx.triangles(G).values()) // 3, 'WR', wr, 'minimal', minimal,
              'parity cert', parity_certificate(G), 'rank', charge_rank(G), 'depth', depth(G, j + 4), flush=True)
