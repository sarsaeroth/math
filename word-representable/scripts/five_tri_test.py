"""Planar graphs with exactly 5 triangles, not 3-colourable. Split by whether some 4-critical
subgraph has only 4 triangles (<=> some edge e with G-e non-3-colourable and <=4 triangles).
Record WR and good-colourability (height 4)."""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multiprocessing import Pool
import networkx as nx
from audit_nt import is_wr_compact, three_colourable
from four_triangles import parse, triangles
from good_colour_test import good_colouring

def work(line):
    adj = parse(line)
    if triangles(adj) != 5 or three_colourable(adj): return None
    core4 = False
    for u in adj:
        for v in adj[u]:
            if v > u and adj[u] & adj[v]:
                adj[u].discard(v); adj[v].discard(u)
                if triangles(adj) <= 4 and not three_colourable(adj): core4 = True
                adj[u].add(v); adj[v].add(u)
                if core4: break
        if core4: break
    G = nx.Graph([(u, v) for u in adj for v in adj[u] if u < v])
    return (core4, is_wr_compact(G), good_colouring(adj))

if __name__ == '__main__':
    tally = {}
    with Pool(4) as pool:
        while True:
            batch = list(itertools.islice(sys.stdin, 20000))
            if not batch: break
            for r in pool.imap_unordered(work, batch, chunksize=200):
                if r is None: continue
                k = f'core4={r[0]} WR={r[1]} good={r[2]}'; tally[k] = tally.get(k, 0) + 1
    print(sys.argv[1], dict(sorted(tally.items())), flush=True)
