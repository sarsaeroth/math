import sys; sys.path.insert(0, '.')
import networkx as nx, itertools
from colour_orient import colour_orientation
from audit_nt import is_wr_compact
exec(open('tw_family.py').read().split('for G in allg:')[0].replace('NMAX = int(sys.argv[1])', 'NMAX = 13'))
def patch(G, v, order):
    x, y, z = order
    n = max(G) + 1; xp, yp, zp, w = n, n+1, n+2, n+3
    H = G.copy(); H.remove_node(v)
    H.add_edges_from([(x, zp), (zp, y), (y, xp), (xp, z), (z, yp), (yp, x), (w, xp), (w, yp), (w, zp)])
    return H
for G in allg[1:] + []:
    for v in [u for u in G if G.degree(u) == 3]:
        for order in itertools.permutations(G[v]):
            H = patch(G, v, order)
            if not nx.check_planarity(H)[0]: continue
            t = sum(nx.triangles(H).values()) // 3
            print('TW n', G.number_of_nodes(), 'patched v', v, '| n', H.number_of_nodes(), 'tri', t,
                  'WR', is_wr_compact(H), 'good colouring', colour_orientation(H) is not None)
