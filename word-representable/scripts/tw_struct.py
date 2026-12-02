import sys
sys.path.insert(0, '.')
import networkx as nx
exec(open('tw_family.py').read().split('for G in allg:')[0].replace('NMAX = int(sys.argv[1])', 'NMAX = 19'))
for G in allg:
    T = [tuple(sorted(c)) for c in nx.enumerate_all_cliques(G) if len(c) == 3]
    D = diamond_edges(G)
    print('n', G.number_of_nodes(), 'm', G.number_of_edges(), 'triangles', T, 'diamond edges', D)
    print('   degrees', sorted(d for _, d in G.degree()), 'edges', sorted(G.edges()))
