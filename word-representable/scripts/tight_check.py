import os
"""Claim tested: the K4-free height-5 graph of charge rank 1 (work/four/height4_k4free_fail_g10.json, first graph)
needs height 5 because a forced tight cycle (|theta(C)| = |C|-4) contains a long directed run."""
import sys, json, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
from functools import reduce
from cert import *
e = json.load(open(os.path.dirname(os.path.abspath(__file__)) + '/four/height4_k4free_fail_g10.json'))[0]
G = nx.Graph(e); E = [tuple(sorted(x)) for x in G.edges()]; eidx = {x: i for i, x in enumerate(E)}
K = kernel_lattice([chain(c, eidx) for c in nonclique4(G)], len(E))
cyc = cycles_upto(G, 10)
tri = [c for c in cyc if len(c) == 3]
rows = [[sum(a * b for a, b in zip(k, chain(c, eidx))) for c in cyc] for k in K]
rows = [r for r in rows if any(r)]
v = rows[0]; g = reduce(math.gcd, [abs(x) for x in v if x]); v = [x // g for x in v]
print('triangle values', sorted(abs(v[i]) for i, c in enumerate(cyc) if len(c) == 3))
viol = [(len(c), v[i]) for i, c in enumerate(cyc) if len(c) >= 4 and not is_clique(G, c) and abs(v[i]) > len(c) - 4]
tight = sorted({(len(c), abs(v[i])) for i, c in enumerate(cyc) if len(c) >= 5 and abs(v[i]) == len(c) - 4})
print('violations', viol[:5], 'tight (length, |theta|):', tight)
