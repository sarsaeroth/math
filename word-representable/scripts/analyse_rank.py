import os
import sys, json, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
from cert import *
print('n=10 graphs without parity certificate: (triangles, charge rank, depth)')
for e in json.load(open(os.path.dirname(os.path.abspath(__file__)) + '/cert_data/conjP_bad_n10_reps.json')):
    G = nx.Graph(e); print(sum(nx.triangles(G).values()) // 3, charge_rank(G), depth(G))
tab = collections.Counter()
for n in (6, 7, 8, 9):
    for d in json.load(open(os.path.dirname(os.path.abspath(__file__)) + f'/out9/minimal_n{n}.json')):
        G = nx.Graph(d['edges']); tab[n, charge_rank(G)] += 1
print('minimal non-WR planar n<=9: (n, charge rank) counts', sorted(tab.items()))
for f in ['height4_k4free_fail_g10.json', 'height4_fail_nt9.json']:
    for e in json.load(open(os.path.dirname(os.path.abspath(__file__)) + '/four/' + f)):
        G = nx.Graph(e); print(f, 'charge rank', charge_rank(G))
