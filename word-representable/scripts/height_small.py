import os
import sys, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
from height import *
for f in ['height4_k4free_fail_g10.json', 'height4_fail_nt9.json']:
    for e in json.load(open(os.path.dirname(os.path.abspath(__file__)) + '/four/' + f)):
        print(f, min_height(nx.Graph(e)))
print('K4', min_height(nx.complete_graph(4)), 'octa', min_height(nx.octahedral_graph()))
