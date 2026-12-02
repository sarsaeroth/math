"""Consistency check implied by Theorem 5's proof: a planar graph with 5 triangles cannot contain both a
non-exceptional 4-triangle core and a 3-sun core. For each non-WR graph, list the triangle arrangements of
the cores G-e (e in a triangle, G-e non-3-colourable with 4 triangles)."""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multiprocessing import Pool
from audit_nt import three_colourable
from four_triangles import parse, triangles
from quad4 import config
def work(line):
    adj = parse(line)
    if triangles(adj) != 5 or three_colourable(adj): return None
    kinds = set()
    for u in list(adj):
        for v in list(adj[u]):
            if v > u and adj[u] & adj[v]:
                adj[u].discard(v); adj[v].discard(u)
                if triangles(adj) == 4 and not three_colourable(adj): kinds.add(config(adj) == '3-sun')
                adj[u].add(v); adj[v].add(u)
    return tuple(sorted(kinds)) if kinds else None
if __name__ == '__main__':
    tally = {}
    with Pool(4) as pool:
        while True:
            batch = list(itertools.islice(sys.stdin, 20000))
            if not batch: break
            for r in pool.imap_unordered(work, batch, chunksize=200):
                if r is not None: tally[r] = tally.get(r, 0) + 1
    print(sys.argv[1], {('mixed' if len(k) == 2 else ('sun only' if k[0] else 'non-sun only')): c for k, c in tally.items()})
