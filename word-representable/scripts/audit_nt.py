"""Audit of Roy-Hariharasubramanian (arXiv:2605.25733) Theorem 5 on all 2-connected
near-triangulations with n vertices (plantri -Pc2m2 n).

Claim: near-triangulation G is WR  <=>  G has no induced subgraph from their Fig. 1.
Every listed graph is verified non-WR, so "WR => list-free" holds by heredity. We test
the other direction: every non-WR near-triangulation must contain a listed graph.

WR test (compact SAT): order vars x(u,v) give an acyclic orientation; reachability
vars R(a,b) are forced by arcs + transitivity; a shortcut exists iff some arc u->w and
non-adjacent x,y satisfy u =>* x =>+ y =>* w (a walk in a DAG is a simple path), so we
forbid arc(u,w) & R*(u,x) & R(x,y) & R*(y,w) for every such quadruple.

Usage: plantri -Pc2m2 -a N | python audit_nt.py N OUTDIR
"""
import sys, json, itertools, os
from multiprocessing import Pool
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Minisat22

sys.setrecursionlimit(10000)


def three_colourable(adj):
    order = sorted(adj, key=lambda v: -len(adj[v]))
    col = {}
    def bt(i):
        if i == len(order):
            return True
        v = order[i]
        used = {col[u] for u in adj[v] if u in col}
        for c in range(3):
            if c not in used:
                col[v] = c
                if bt(i + 1):
                    return True
                del col[v]
        return False
    return bt(0)


def is_wr_compact(G):
    adj = {v: set(G[v]) for v in G}
    if three_colourable(adj):
        return True
    V = list(G)
    n = len(V)
    idx = {v: i for i, v in enumerate(V)}
    cnt = [0]
    def new():
        cnt[0] += 1
        return cnt[0]
    X = {}
    for i in range(n):
        for j in range(i + 1, n):
            X[i, j] = new()
    def before(a, b):  # literal "a before b"
        return X[a, b] if a < b else -X[b, a]
    R = {(a, b): new() for a in range(n) for b in range(n) if a != b}
    s = Minisat22()
    for a, b, c in itertools.permutations(range(n), 3):
        s.add_clause([-before(a, b), -before(b, c), before(a, c)])
        s.add_clause([-R[a, b], -R[b, c], R[a, c]])
    E = [(idx[u], idx[v]) for u, v in G.edges()]
    for a, b in E:
        s.add_clause([-before(a, b), R[a, b]])
        s.add_clause([-before(b, a), R[b, a]])
    for a in range(n):
        for b in range(n):
            if a != b:
                s.add_clause([-R[a, b], before(a, b)])  # reachability respects order
    nonadj = [(x, y) for x in range(n) for y in range(n)
              if x != y and not G.has_edge(V[x], V[y])]
    def Rstar(a, b):
        return None if a == b else R[a, b]
    for a, b in E:
        for u, w in ((a, b), (b, a)):
            for x, y in nonadj:
                if x == w or y == u:
                    continue
                cl = [-before(u, w), -R[x, y]]
                r1, r2 = Rstar(u, x), Rstar(y, w)
                if r1 is not None:
                    cl.append(-r1)
                if r2 is not None:
                    cl.append(-r2)
                s.add_clause(cl)
    ok = s.solve()
    s.delete()
    return ok


def parse_plantri_ascii(line):
    n_str, rest = line.split(None, 1)
    G = nx.Graph()
    for i, nb in enumerate(rest.strip().split(',')):
        for ch in nb:
            G.add_edge(i, ord(ch) - ord('a'))
    return G


PATTERNS = None


def load_patterns(path):
    data = json.load(open(path))
    return [(name, nx.Graph(e)) for name, e in data]


def init(path):
    global PATTERNS
    PATTERNS = load_patterns(path)


def contains_pattern(G):
    n, m = G.number_of_nodes(), G.number_of_edges()
    for name, P in PATTERNS:
        if P.number_of_nodes() > n or P.number_of_edges() > m:
            continue
        if GraphMatcher(G, P).subgraph_is_isomorphic():
            return name
    return None


def work(line):
    G = parse_plantri_ascii(line)
    if is_wr_compact(G):
        return ('wr', None, None)
    hit = contains_pattern(G)
    if hit is not None:
        return ('nonwr_listed', hit, None)
    return ('COUNTEREXAMPLE', None, sorted(G.edges()))


def main():
    n, outdir, patpath = int(sys.argv[1]), sys.argv[2], sys.argv[3]
    os.makedirs(outdir, exist_ok=True)
    stats = {'graphs': 0, 'wr': 0, 'nonwr_listed': 0, 'COUNTEREXAMPLE': 0}
    hits = {}
    bad = []
    with Pool(14, initializer=init, initargs=(patpath,)) as pool:
        # bounded batches: imap_unordered would otherwise slurp all of stdin into memory
        while True:
            batch = list(itertools.islice(sys.stdin, 20000))
            if not batch:
                break
            for t, name, e in pool.imap_unordered(work, batch, chunksize=64):
                stats['graphs'] += 1
                stats[t] += 1
                if name:
                    hits[name] = hits.get(name, 0) + 1
                if e:
                    bad.append(e)
            print('progress', n, stats, flush=True)
    res = {'n': n, 'stats': stats, 'first_pattern_hit': hits, 'counterexamples': bad}
    json.dump(res, open(f'{outdir}/audit_n{n}.json', 'w'), indent=1)
    print('DONE', n, stats, 'counterexamples', len(bad), flush=True)


if __name__ == '__main__':
    main()
