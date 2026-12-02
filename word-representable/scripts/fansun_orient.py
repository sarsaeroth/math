import os
"""Print a minimum-height semi-transitive orientation of H_j = G_j - r_0 as a level function."""
import sys, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
from pysat.solvers import Minisat22
import height as HT

def named(j):
    G = nx.Graph(); r = [f'r{i}' for i in range(2 * j + 2)]
    for i in range(2 * j + 2): G.add_edge('h', r[i])
    for i in range(2 * j + 1): G.add_edge(r[i], r[i + 1])
    ears = []
    for i in range(1, 2 * j, 2):
        e = f'e{i}'; ears.append(e); G.add_edges_from([(e, r[i]), (e, r[i + 1])])
    for a, b in zip(ears, ears[1:]): G.add_edge(a, b)
    G.add_edges_from([('c', r[0]), ('c', r[-1]), ('c', ears[0])])
    return G

def check_semitransitive(G, lev):
    """brute force: orientation u->v iff lev[u]<lev[v]; returns longest path vertices if no shortcut else None."""
    D = nx.DiGraph((u, v) if lev[u] < lev[v] else (v, u) for u, v in G.edges())
    assert all(lev[u] != lev[v] for u, v in G.edges())
    for u, w in D.edges():
        for p in nx.all_simple_paths(D, u, w):
            if len(p) >= 4 and any(not G.has_edge(p[a], p[b]) for a in range(len(p)) for b in range(a + 2, len(p))):
                return None
    return nx.dag_longest_path_length(D) + 1

if __name__ == '__main__':
    j = int(sys.argv[1]); G = named(j); G.remove_node('r0')
    h = HT.min_height(G)
    # recover levels: longest path ending at v in some height-h orientation; re-solve and read the model
    V = list(G); n = len(V)
    import types
    # monkeypatch: capture model
    orig = Minisat22.delete
    model = {}
    def grab(self):
        m = self.get_model()
        if m: model['m'] = m
        orig(self)
    Minisat22.delete = grab
    HT.has_height(G, h)
    m = set(x for x in model['m'] if x > 0)
    idx = {v: i for i, v in enumerate(V)}
    X = {}; cnt = 0
    for a in range(n):
        for b in range(a + 1, n): cnt += 1; X[a, b] = cnt
    before = lambda a, b: (X[a, b] in m) if a < b else (X[b, a] not in m)
    D = nx.DiGraph((u, v) if before(idx[u], idx[v]) else (v, u) for u, v in G.edges())
    lev = {}
    for v in nx.topological_sort(D): lev[v] = 1 + max([lev[u] for u in D.predecessors(v)], default=0)
    print('j', j, 'height', h, 'check', check_semitransitive(G, lev))
    print(' h', lev['h'], ' c', lev['c'])
    print(' rim ', [lev[f'r{i}'] for i in range(1, 2 * j + 2)])
    print(' ears', [lev[f'e{i}'] for i in range(1, 2 * j, 2)])
