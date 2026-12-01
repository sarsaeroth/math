import os
"""Semi-transitive height: has_height(G,h) = exists semi-transitive orientation whose longest directed path has
<= h vertices.  Claim tested: every word-representable near-triangulation has height <= 5.
Usage: plantri -Pc2m2 -a n | python height.py n procs"""
import sys, itertools, json, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multiprocessing import Pool
import networkx as nx
from pysat.solvers import Minisat22
from audit_nt import is_wr_compact, three_colourable

def has_height(G, h):
    V = list(G); n = len(V); idx = {v: i for i, v in enumerate(V)}
    cnt = [0]
    def new():
        cnt[0] += 1; return cnt[0]
    X = {(i, j): new() for i in range(n) for j in range(i + 1, n)}
    before = lambda a, b: X[a, b] if a < b else -X[b, a]
    R = {(a, b): new() for a in range(n) for b in range(n) if a != b}
    Y = {(v, k): new() for v in range(n) for k in range(2, h + 1)}      # level(v) >= k
    s = Minisat22()
    for a, b, c in itertools.permutations(range(n), 3):
        s.add_clause([-before(a, b), -before(b, c), before(a, c)])
        s.add_clause([-R[a, b], -R[b, c], R[a, c]])
    E = [(idx[u], idx[v]) for u, v in G.edges()]
    for a, b in E:
        for u, w in ((a, b), (b, a)):
            s.add_clause([-before(u, w), R[u, w]])
            s.add_clause([-before(u, w), Y[w, 2]])
            for k in range(2, h): s.add_clause([-before(u, w), -Y[u, k], Y[w, k + 1]])
            s.add_clause([-before(u, w), -Y[u, h]])
    for a in range(n):
        for b in range(n):
            if a != b: s.add_clause([-R[a, b], before(a, b)])
    nonadj = [(x, y) for x in range(n) for y in range(n) if x != y and not G.has_edge(V[x], V[y])]
    for a, b in E:
        for u, w in ((a, b), (b, a)):
            for x, y in nonadj:
                if x == w or y == u: continue
                cl = [-before(u, w), -R[x, y]]
                if u != x: cl.append(-R[u, x])
                if y != w: cl.append(-R[y, w])
                s.add_clause(cl)
    ok = s.solve(); s.delete()
    return ok

def min_height(G, hmax=12):
    for h in range(2, hmax + 1):
        if has_height(G, h): return h
    return None

def work(line):
    _, rest = line.split(None, 1)
    G = nx.Graph()
    for i, nb in enumerate(rest.strip().split(',')):
        for ch in nb: G.add_edge(i, ord(ch) - 97)
    if three_colourable({v: set(G[v]) for v in G}): return ('3col', None)
    if has_height(G, 5): return ('h<=5', None)
    if is_wr_compact(G): return ('WR_height>5', sorted(G.edges()))
    return ('nonWR', None)

if __name__ == '__main__':
    n = int(sys.argv[1]); tally = collections.Counter(); out = []
    with Pool(int(sys.argv[2])) as pool:
        while True:
            batch = list(itertools.islice(sys.stdin, 20000))
            if not batch: break
            for t, e in pool.imap_unordered(work, batch, chunksize=100):
                tally[t] += 1
                if e:
                    out.append(e); open(os.path.dirname(os.path.abspath(__file__)) + f'/cert_data/height6_n{n}.jsonl', 'a').write(json.dumps(e) + '\n')
            print('progress', n, dict(tally), flush=True)
    print('DONE', n, dict(tally), 'height>5 examples', len(out))
