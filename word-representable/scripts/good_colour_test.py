"""Test of the claims behind the proof strategy for the 4-triangle conjecture.

For every 2-connected plane graph G with exactly 4 triangles that is not 3-colourable
but is word-representable:
  C1: G has a good 4-colouring (proper, no bad 4-cycle = rainbow 4-cycle coloured
      1,2,3,4 in cyclic order, unless the 4 vertices span a K4);
  C2: G has a good 4-colouring in which colour 4 is used on exactly one vertex.
Non-WR graphs are also checked: they must have NO good colouring (Lemma A).
2-connected suffices: good colourings of blocks glue at cut vertices by permuting colours.

Usage: plantri -pc2m2 -e:2n-2 -a n | python good_colour_test.py n
"""
import sys, os, itertools, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multiprocessing import Pool
import networkx as nx
from pysat.solvers import Minisat22
from audit_nt import is_wr_compact, three_colourable
from four_triangles import parse, triangles


def four_cycles(adj):
    """Each 4-cycle once, as a tuple (a,b,c,d) in cyclic order."""
    out = set()
    for a in adj:
        for b, d in itertools.combinations(adj[a], 2):
            for c in adj[b] & adj[d]:
                if c != a:
                    cyc = (a, b, c, d)
                    # canonical: rotate/reflect to minimal tuple
                    rots = [cyc[i:] + cyc[:i] for i in range(4)]
                    rots += [tuple(reversed(r)) for r in rots]
                    out.add(min(rots))
    return out


BAD = []  # colour patterns around a cycle that are bad: consecutive mod 4, either direction
for s in range(4):
    for d in (1, -1):
        BAD.append(tuple((s + d * i) % 4 for i in range(4)))


def good_colouring(adj, single=None):
    """single: if given, colour 3 is used only on vertex `single`."""
    V = list(adj)
    x = {(v, c): 1 + 4 * i + c for i, v in enumerate(V) for c in range(4)}
    s = Minisat22()
    for v in V:
        s.add_clause([x[v, c] for c in range(4)])
        for u in adj[v]:
            if u > v:
                for c in range(4):
                    s.add_clause([-x[v, c], -x[u, c]])
    for cyc in four_cycles(adj):
        a, b, c, d = cyc
        if b in adj[d] and a in adj[c]:
            continue  # spans K4
        for pat in BAD:
            s.add_clause([-x[w, k] for w, k in zip(cyc, pat)])
    if single is not None:
        s.add_clause([x[single, 3]])
        for v in V:
            if v != single:
                s.add_clause([-x[v, 3]])
    ok = s.solve()
    s.delete()
    return ok


def work(line):
    adj = parse(line)
    if triangles(adj) != 4 or three_colourable(adj):
        return None
    G = nx.Graph([(u, v) for u in adj for v in adj[u] if u < v])
    wr = is_wr_compact(G)
    c1 = good_colouring(adj)
    c2 = c1 and any(good_colouring(adj, v) for v in adj)
    return (wr, c1, c2, None if (c2 or not wr) else sorted(G.edges()))


if __name__ == '__main__':
    n = int(sys.argv[1])
    tally = {}
    fails = []
    with Pool(4) as pool:
        while True:
            batch = list(itertools.islice(sys.stdin, 50000))
            if not batch:
                break
            for r in pool.imap_unordered(work, batch, chunksize=500):
                if r is None:
                    continue
                key = f'WR={r[0]} good={r[1]} single={r[2]}'
                tally[key] = tally.get(key, 0) + 1
                if r[3]:
                    fails.append(r[3])
    print('n', n, '(embeddings):', tally, flush=True)
    json.dump(fails, open(f'four/goodcol_fail_n{n}.json', 'w'))
