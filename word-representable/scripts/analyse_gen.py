import os
"""For the rank-1 graphs: the primitive generator g of Hom(Z1/Z4, Z), its values on triangles and the
largest |g(C)| over non-clique 5-cycles.  WR needs k*g (k odd) with |k g(T)|=1 and |k g(C5)|<=1."""
import sys, json, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
from cert import *
from functools import reduce
for e in json.load(open('conjP_bad_n10_reps.json')):
    G = nx.Graph(e); E = [tuple(sorted(x)) for x in G.edges()]; eidx = {x: i for i, x in enumerate(E)}
    K = kernel_lattice([chain(c, eidx) for c in nonclique4(G)], len(E))
    cyc = cycles_upto(G, 5)
    tri = [c for c in cyc if len(c) == 3]; c5 = [c for c in cyc if len(c) == 5 and not is_clique(G, c)]
    rows = []
    for k in K:
        vals = [sum(a * b for a, b in zip(k, chain(c, eidx))) for c in tri + c5]
        if any(vals): rows.append(vals)
    # rank 1: all rows proportional; take gcd-normalised first
    v = rows[0]; g = reduce(math.gcd, [abs(x) for x in v]); v = [x // g for x in v]
    assert all(r[i] * v[0] == r[0] * v[i] for r in rows for i in range(len(v))) or v[0] == 0
    tv = v[:len(tri)]; fv = v[len(tri):]
    print('triangles', len(tri), 'g(T)', sorted(map(abs, tv)), 'max |g(C5)|', max(map(abs, fv)), 'sum signs', sum(tv))
