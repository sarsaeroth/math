"""2-connected plane graphs with exactly 4 triangles and all other faces 4-faces (m = 2n-2).
Group by triangle configuration; record 3-colourability and WR.
Usage: plantri -pc2m2 -e{2n-2}:{2n-2} -a n | python quad4.py n
"""
import sys, os, itertools, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multiprocessing import Pool
import networkx as nx
from audit_nt import is_wr_compact, three_colourable
from four_triangles import parse, triangles


def config(adj):
    T = []
    for u in adj:
        for v in adj[u]:
            if v > u:
                for w in adj[u] & adj[v]:
                    if w > v:
                        T.append(frozenset((u, v, w)))
    ov = sorted(len(a & b) for a, b in itertools.combinations(T, 2))
    if len(set().union(*T)) == 4:
        return 'K4'
    sun = any(all(len(t & s) == 2 for s in T if s != t) for t in T)
    return ('3-sun' if sun else 'overlaps' + ''.join(map(str, ov)))


def work(line):
    adj = parse(line)
    if triangles(adj) != 4:
        return None
    c = config(adj)
    col = three_colourable(adj)
    G = nx.Graph([(u, v) for u in adj for v in adj[u] if u < v])
    wr = True if col else is_wr_compact(G)
    return (c, col, wr, None if wr else sorted(G.edges()))


if __name__ == '__main__':
    n = int(sys.argv[1])
    tally = {}
    nonwr = []
    with Pool(4) as pool:
        while True:
            batch = list(itertools.islice(sys.stdin, 50000))
            if not batch:
                break
            for r in pool.imap_unordered(work, batch, chunksize=500):
                if r is None:
                    continue
                key = f'{r[0]} 3col={r[1]} WR={r[2]}'
                tally[key] = tally.get(key, 0) + 1
                if r[3]:
                    nonwr.append((r[0], r[3]))
    print('n', n, '(embeddings, not iso classes):')
    for k in sorted(tally):
        print('   ', k, tally[k])
    json.dump(nonwr, open(f'four/quad4_nonwr_n{n}.json', 'w'))
