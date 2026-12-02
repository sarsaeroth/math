import os
"""Brute-force check of the explicit orientation of G_j showing depth(G_j) >= j+3 (REPORT.md, Theorem G(ii)):
levels h=1, odd rim 2, even rim 3 (incl. r_0), e_{2j-1}=4, ..., e_1=j+3, c=j+4; arcs go up.
Claim: acyclic, and exactly one pair (arc u->w, directed u-w path on >=4 vertices, not a clique): the outer cycle."""
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
from fansun_orient import named
for j in range(1, 10):
    G = named(j)
    lev = {'h': 1, 'c': j + 4}
    for i in range(0, 2 * j + 2): lev[f'r{i}'] = 2 if i % 2 else 3
    for k, i in enumerate(range(2 * j - 1, 0, -2)): lev[f'e{i}'] = 4 + k
    assert all(lev[u] != lev[v] for u, v in G.edges())
    D = nx.DiGraph((u, v) if lev[u] < lev[v] else (v, u) for u, v in G.edges())
    sc = []
    for u, w in D.edges():
        for p in nx.all_simple_paths(D, u, w):
            if len(p) >= 4 and any(not G.has_edge(p[a], p[b]) for a in range(len(p)) for b in range(a + 2, len(p))):
                sc.append(p)
    print('j', j, 'shortcuts:', len(sc), 'sizes', [len(p) for p in sc], 'expected size', j + 3)
