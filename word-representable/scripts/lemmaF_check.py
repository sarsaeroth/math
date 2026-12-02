"""End-to-end SAT check of Lemma F (adapted colourings) on constructed Pl4 graphs.
For each face f0 and each placement of the fifth triangle:
 (d) T5 on edge c1c2 of f0 (apex inside): face-tame good colouring with
     (F1) if |f0|=5: once-used colour of f0 not at the vertex opposite c1c2;
     (F2) every K-vertex r outside f0 adjacent to c1,c2: c(r)=third colour of f0 or {c(c1),c(c2)} not opposite.
 (e) chord c1c3 of a 5-face f0 where c2 is the only common K-neighbour of c1,c3:
     face-tame good colouring of K with c(c1)!=c(c3) that is also good on K + c1c3."""
import sys, itertools
sys.path.insert(0, '.')
import networkx as nx
from pysat.solvers import Minisat22
import verify_face_tame as V
from good_colour_test import four_cycles, BAD

def base(G, extra_edge=None):
    idx = {v: i for i, v in enumerate(G)}
    H = nx.relabel_nodes(G, idx)
    if extra_edge: H = H.copy(); H.add_edge(*extra_edge)
    adj = {v: set(H[v]) for v in H}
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
    return s, x, new

def tame(s, x, new, F):
    for f in F:
        sel = [new() for k in range(4)]
        for k in range(4):
            for v in f: s.add_clause([-sel[k], -x(v, k)])
        s.add_clause(sel)

OPP = [(0, 2), (2, 0), (1, 3), (3, 1)]
fails = checked = 0
for name, Hg, _ in V.graphs + V.patched:
    G = nx.convert_node_labels_to_integers(Hg)
    F = V.faces(G)
    for f in F:
        L = len(f)
        for i in range(L):
            c1, c2 = f[i], f[(i + 1) % L]
            s, x, new = base(G); tame(s, x, new, F)
            if L == 5:   # (F1): vertex opposite edge c1c2 is f[i+3]; its colour must repeat on f
                o = f[(i + 3) % L]
                for k in range(4):
                    s.add_clause([-x(o, k)] + [x(v, k) for v in f if v != o])
            others = [v for v in f if v not in (c1, c2)]
            for r in (set(G[c1]) & set(G[c2])) - set(f):
                # forbid: c1,c2 opposite pair AND c(r) not in face colours (as third colour)
                for a, b in OPP:
                    for k in range(4):
                        # c(r)=k with k not equal to any colour on f0: encode as clause over face colours
                        s.add_clause([-x(c1, a), -x(c2, b), -x(r, k)] + [x(v, k) for v in others])
            ok = s.solve(); s.delete(); checked += 1
            if not ok: fails += 1; print('FAIL d', name, L, f, i)
            if L == 5:
                c3 = f[(i + 2) % L]
                if set(G[c1]) & set(G[c3]) == {c2}:
                    s, x, new = base(G, (c1, c3)); tame(s, x, new, F)
                    for k in range(4): s.add_clause([-x(c1, k), -x(c3, k)])
                    ok = s.solve(); s.delete(); checked += 1
                    if not ok: fails += 1; print('FAIL e', name, f, i)
print('placements checked', checked, 'failures', fails)
