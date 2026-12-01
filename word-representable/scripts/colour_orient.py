"""Does G have a proper 4-colouring c such that orienting u->v when c(u)<c(v) is semi-transitive?
Only possible shortcut: a path v1v2v3v4 coloured 1,2,3,4 with v1~v4, not a clique."""
import sys, itertools
sys.path.insert(0, '.')
import networkx as nx
from pysat.solvers import Minisat22

def colour_orientation(G):
    V = list(G); idx = {v: i for i, v in enumerate(V)}
    X = lambda v, c: idx[v] * 4 + c + 1
    s = Minisat22()
    for v in V:
        s.add_clause([X(v, c) for c in range(4)])
        for c, d in itertools.combinations(range(4), 2): s.add_clause([-X(v, c), -X(v, d)])
    for u, v in G.edges():
        for c in range(4): s.add_clause([-X(u, c), -X(v, c)])
    for v1 in V:
        for v2 in G[v1]:
            for v3 in G[v2]:
                if v3 == v1: continue
                for v4 in G[v3]:
                    if v4 in (v1, v2) or not G.has_edge(v1, v4): continue
                    S = (v1, v2, v3, v4)
                    if all(G.has_edge(a, b) for a, b in itertools.combinations(S, 2)): continue
                    s.add_clause([-X(v1, 0), -X(v2, 1), -X(v3, 2), -X(v4, 3)])
    if not s.solve(): return None
    m = set(l for l in s.get_model() if l > 0)
    return {v: next(c for c in range(4) if X(v, c) in m) for v in V}

if __name__ == '__main__':
    exec(open('tw_family.py').read().split('for G in allg:')[0].replace('NMAX = int(sys.argv[1])', 'NMAX = 40'))
    for G in allg:
        col = colour_orientation(G)
        print('TW n', G.number_of_nodes(), 'colour-order orientation exists:', col is not None,
              '' if col is None else 'class sizes ' + str([list(col.values()).count(c) for c in range(4)]))
    import havel
