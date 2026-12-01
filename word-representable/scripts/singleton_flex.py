"""For each 5-face f of each constructed Pl4 graph (networkx embedding) and each position k on f:
is there a face-tame good colouring whose once-used colour on f is NOT at position k? And for each
consecutive triple, one whose once-used colour IS inside the triple?"""
import sys, itertools, random
sys.path.insert(0, '.')
import networkx as nx
from pysat.solvers import Minisat22
import verify_face_tame as V   # builds graphs list at import (prints); reuse functions
from good_colour_test import four_cycles, BAD

def solver(G):
    idx = {v: i for i, v in enumerate(G)}
    adj = {idx[v]: {idx[u] for u in G[v]} for v in G}
    x = lambda v, c: 1 + 4 * v + c
    s = Minisat22(); top = [4 * len(adj) + 1]
    def new():
        top[0] += 1; return top[0]
    for v in adj:
        s.add_clause([x(v, c) for c in range(4)])
        for u in adj[v]:
            if u > v:
                for c in range(4): s.add_clause([-x(v, c), -x(u, c)])
    for a, b, c_, d in four_cycles(adj):
        if b in adj[d] and a in adj[c_]: continue
        for pat in BAD: s.add_clause([-x(w, k) for w, k in zip((a, b, c_, d), pat)])
    F = [[idx[v] for v in f] for f in V.faces(G)]
    for f in F:
        sel = [new() for k in range(4)]
        for k in range(4):
            for v in f: s.add_clause([-sel[k], -x(v, k)])
        s.add_clause(sel)
    return s, F, x, new

def singleton_at(s, f, k, x, new):
    """literal set forcing: colour of f[k] appears on no other vertex of f"""
    lits = []
    for c in range(4):
        y = new()   # y -> f[k] has colour c and no other face vertex has c
        s.add_clause([-y, x(f[k], c)])
        for j, v in enumerate(f):
            if j != k: s.add_clause([-y, -x(v, c)])
        lits.append(y)
    z = new(); s.add_clause([-z] + lits); return z

bad = 0; checked = 0
for name, H, _ in V.graphs + V.patched:
    G = nx.convert_node_labels_to_integers(H)
    s, F, x, new = solver(G)
    S = {}
    for fi, f in enumerate(F):
        if len(f) != 5: continue
        for k in range(5): S[fi, k] = singleton_at(s, f, k, x, new)
    for fi, f in enumerate(F):
        if len(f) != 5: continue
        for k in range(5):
            checked += 1
            # avoid position k: some other position is the singleton
            ok1 = s.solve(assumptions=[]) and any(s.solve(assumptions=[S[fi, j]]) for j in range(5) if j != k)
            ok2 = any(s.solve(assumptions=[S[fi, j]]) for j in (k, (k+1) % 5, (k+2) % 5))
            if not (ok1 and ok2): bad += 1; print('FAIL', name, G.number_of_nodes(), f, k, ok1, ok2)
    s.delete()
print('5-face positions checked', checked, 'failures', bad)
