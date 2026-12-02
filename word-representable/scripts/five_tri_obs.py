"""For 5-triangle non-3-col non-WR planar graphs with a 4-triangle core: is there an edge e with
G-e non-3-col, <=4 triangles, triangles of G-e forming a 3-sun (so G-e contains a 3-sun quadrangulation)?"""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multiprocessing import Pool
import networkx as nx
from audit_nt import is_wr_compact, three_colourable
from four_triangles import parse, triangles
from quad4 import config

def work(line):
    adj = parse(line)
    if triangles(adj) != 5 or three_colourable(adj): return None
    core4 = sun = False
    for u in list(adj):
        for v in list(adj[u]):
            if v > u and adj[u] & adj[v]:
                adj[u].discard(v); adj[v].discard(u)
                if triangles(adj) == 4 and not three_colourable(adj):
                    core4 = True
                    if config(adj) == '3-sun': sun = True
                adj[u].add(v); adj[v].add(u)
    if not core4: return None
    G = nx.Graph([(u, v) for u in adj for v in adj[u] if u < v])
    return (is_wr_compact(G), sun)

if __name__ == '__main__':
    tally = {}
    with Pool(4) as pool:
        while True:
            batch = list(itertools.islice(sys.stdin, 20000))
            if not batch: break
            for r in pool.imap_unordered(work, batch, chunksize=200):
                if r is None: continue
                k = f'WR={r[0]} sunCore={r[1]}'; tally[k] = tally.get(k, 0) + 1
    print(sys.argv[1], dict(sorted(tally.items())), flush=True)
