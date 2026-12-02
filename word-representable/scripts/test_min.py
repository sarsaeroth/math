import os
import json, sys, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
from cert import *
from audit_nt import is_wr_compact
rows = []
for n in (6, 7, 8, 9):
    for i, d in enumerate(json.load(open(os.path.dirname(os.path.abspath(__file__)) + f'/out9/minimal_n{n}.json'))):
        G = nx.Graph(d['edges'])
        rows.append((n, i, d['triangles'], d['K4'], d['near_triangulation'], parity_certificate(G), depth(G)))
for r in rows: print(*r)
import collections
print(collections.Counter((r[0], r[5], r[6]) for r in rows))
print('patterns')
for name, e in json.load(open(os.path.dirname(os.path.abspath(__file__)) + '/patterns_n13.json')):
    G = nx.Graph(e); print(name, G.number_of_nodes(), parity_certificate(G), depth(G, 7))
