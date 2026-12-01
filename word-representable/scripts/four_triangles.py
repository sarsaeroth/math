"""Minimal non-WR planar graphs with exactly 4 triangles, on n vertices.

Input: plantri -pc2m2 -e:2n-2 -a n  (2-connected plane graphs; a planar graph with exactly
4 triangles has 2E >= 3*4 + 4(F-4), i.e. E <= 2n-2 by Euler). Minimal non-WR graphs are
2-connected, so this input covers them (embeddings repeat; we dedupe at the end).
A minimal non-WR graph with <=4 triangles is non-3-colourable, hence (Grunbaum-Aksenov)
has exactly 4 triangles.

Usage: plantri ... | python four_triangles.py N OUTDIR
"""
import sys, json, itertools, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multiprocessing import Pool
import networkx as nx
from audit_nt import is_wr_compact, three_colourable


def parse(line):
    _, rest = line.split(None, 1)
    adj = {}
    for i, nb in enumerate(rest.strip().split(',')):
        adj[i] = {ord(c) - 97 for c in nb}
    return adj


def triangles(adj):
    t = 0
    for u in adj:
        for v in adj[u]:
            if v > u:
                t += sum(1 for w in adj[u] & adj[v] if w > v)
    return t


def work(line):
    adj = parse(line)
    if triangles(adj) != 4:
        return None
    if three_colourable(adj):
        return None
    G = nx.Graph([(u, v) for u in adj for v in adj[u] if u < v])
    if is_wr_compact(G):
        return None
    for v in list(G):
        H = G.copy(); H.remove_node(v)
        if not is_wr_compact(H):
            return ('nonmin', None)
    return ('min', sorted(G.edges()))


def main():
    n, outdir = int(sys.argv[1]), sys.argv[2]
    os.makedirs(outdir, exist_ok=True)
    seen = {}
    reps = []
    stats = {'lines': 0, 'nonwr_nonminimal': 0, 'minimal_embeddings': 0}
    with Pool(int(os.environ.get('WORKERS', '4'))) as pool:
        while True:
            batch = list(itertools.islice(sys.stdin, 50000))
            if not batch:
                break
            stats['lines'] += len(batch)
            for r in pool.imap_unordered(work, batch, chunksize=500):
                if r is None:
                    continue
                if r[0] == 'nonmin':
                    stats['nonwr_nonminimal'] += 1
                    continue
                stats['minimal_embeddings'] += 1
                G = nx.Graph(r[1])
                k = nx.weisfeiler_lehman_graph_hash(G, iterations=4)
                if any(nx.is_isomorphic(G, R) for R in seen.get(k, [])):
                    continue
                seen.setdefault(k, []).append(G)
                reps.append(r[1])
            if stats['lines'] % 1000000 < 50000:
                print('progress', n, stats, 'distinct minimal', len(reps), flush=True)
    info = []
    for e in reps:
        G = nx.Graph(e)
        info.append({'edges': e, 'm': len(e), 'degrees': sorted(d for _, d in G.degree()),
                     'K4': any(len(c) >= 4 for c in nx.find_cliques(G)),
                     'three_connected': nx.node_connectivity(G) >= 3})
    json.dump({'n': n, 'stats': stats, 'minimal': info}, open(f'{outdir}/four_tri_n{n}.json', 'w'), indent=1)
    print('DONE', n, stats, 'distinct minimal', len(reps), flush=True)


if __name__ == '__main__':
    main()
