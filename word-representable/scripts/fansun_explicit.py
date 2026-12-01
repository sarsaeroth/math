import os
"""Brute-force check of the explicit semi-transitive orientation of H_j = G_j - r_0 (REPORT.md, Theorem H):
levels h=1, odd rim vertices 2, even rim vertices 3, c=3, e_{2j-1}=4, e_{2j-3}=5, ..., e_1=j+3; arcs go up."""
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fansun_orient import named, check_semitransitive
for j in range(1, 11):
    G = named(j); G.remove_node('r0')
    lev = {'h': 1, 'c': 3}
    for i in range(1, 2 * j + 2): lev[f'r{i}'] = 2 if i % 2 else 3
    for k, i in enumerate(range(2 * j - 1, 0, -2)): lev[f'e{i}'] = 4 + k
    print('j', j, 'n', G.number_of_nodes(), 'semi-transitive, height', check_semitransitive(G, lev))
