"""Test of the claim: every word-representable planar graph has a good 4-colouring
(equivalently a semi-transitive orientation whose longest directed path has <= 4 vertices).
Input: plantri ascii on stdin. Prints tallies and dumps counterexamples."""
import sys, os, itertools, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multiprocessing import Pool
import networkx as nx
from audit_nt import is_wr_compact, three_colourable
from four_triangles import parse
from good_colour_test import good_colouring

def work(line):
    adj = parse(line)
    if three_colourable(adj):
        return ('3col', None)
    if any(adj[a] & adj[b] & adj[c] for a in adj for b in adj[a] if b > a for c in adj[a] & adj[b] if c > b):
        return ('hasK4', None)
    G = nx.Graph([(u, v) for u in adj for v in adj[u] if u < v])
    wr = is_wr_compact(G)
    if not wr:
        return ('nonWR', None)
    return ('WR good', None) if good_colouring(adj) else ('WR NOT good', sorted(G.edges()))

if __name__ == '__main__':
    tag = sys.argv[1]; tally = {}; bad = []
    with Pool(4) as pool:
        while True:
            batch = list(itertools.islice(sys.stdin, 20000))
            if not batch: break
            for k, e in pool.imap_unordered(work, batch, chunksize=200):
                tally[k] = tally.get(k, 0) + 1
                if e: bad.append(e)
    print(tag, tally, flush=True)
    json.dump(bad, open(f'four/height4_k4free_fail_{tag}.json', 'w'))
