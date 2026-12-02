import sys; sys.path.insert(0, '.')
import networkx as nx, itertools
def check(G, col):
    D = nx.DiGraph([(u, v) if col[u] < col[v] else (v, u) for u, v in G.edges()])
    assert all(col[u] != col[v] for u, v in G.edges())
    return all(not (len(p) >= 4 and not all(D.has_edge(p[i], p[j]) for i in range(len(p)) for j in range(i+1, len(p))))
               for u, v in D.edges() for p in nx.all_simple_paths(D, u, v))
M = nx.Graph([('h','a1'),('h','b1'),('a1','b1'),('a1','t1'),('b1','t1'),('h','a2'),('h','b2'),('a2','b2'),('a2','t2'),('b2','t2'),('t1','t2')])
col = {'h':0,'a1':1,'b1':2,'t1':0,'a2':2,'b2':3,'t2':1}
print('Moser spindle: 4 triangles', sum(nx.triangles(M).values())//3, '| hand colouring gives semi-transitive orientation:', check(M, col))
