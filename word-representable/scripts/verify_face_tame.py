"""Check of Lemma E (face-tame good colourings): every non-exceptional Pl4 graph K built as in
Theorem 2 has, in its plane embedding, a good 4-colouring with <= 3 colours on every face.
Existence is checked by SAT on the graphs from verify_tw_proof / verify_patch_lemma constructions."""
import sys, random, itertools
sys.path.insert(0, '.')
import networkx as nx
from pysat.solvers import Minisat22
from verify_tw_proof import diamond_expand, havel_substitute, diamond_edges
from verify_patch_lemma import apply_patch
from good_colour_test import four_cycles, BAD
random.seed(2)

def faces(G):
    ok, emb = nx.check_planarity(G)
    assert ok
    seen, out = set(), []
    for u, v in emb.edges():
        if (u, v) in seen: continue
        f = emb.traverse_face(u, v, mark_half_edges=seen)
        out.append(f)
    return out

def face_tame(G):
    idx = {v: i for i, v in enumerate(G)}
    adj = {idx[v]: {idx[u] for u in G[v]} for v in G}
    x = lambda v, c: 1 + 4 * v + c
    s = Minisat22()
    for v in adj:
        s.add_clause([x(v, c) for c in range(4)])
        for u in adj[v]:
            if u > v:
                for c in range(4): s.add_clause([-x(v, c), -x(u, c)])
    for a, b, c_, d in four_cycles(adj):
        if b in adj[d] and a in adj[c_]: continue
        for pat in BAD: s.add_clause([-x(w, k) for w, k in zip((a, b, c_, d), pat)])
    F = faces(G)
    top = 4 * len(adj) + 1
    for f in F:
        fv = [idx[v] for v in set(f)]
        assert len(f) <= 5, ('long face', len(f))
        # at most 3 colours on the face: some colour k unused
        sel = []
        for k in range(4):
            y = top; top += 1; sel.append(y)
            for v in fv: s.add_clause([-y, -x(v, k)])
        s.add_clause(sel)
    ok = s.solve(); s.delete()
    return ok, max(len(f) for f in F)

K4 = nx.complete_graph(4)
M, _ = diamond_expand(K4, {0: 0, 1: 1, 2: 2, 3: 3}, 0, 1)
from colour_orient import colour_orientation
graphs = []
G, c = M, colour_orientation(M)
for step in range(4):
    graphs.append(('TW', G, c)); D = diamond_edges(G)
    for e in D[:3]: graphs.append(('TW1', *havel_substitute(G, c, *e)))
    for e, f in list(itertools.combinations(D, 2))[:6]:
        if set(e) & set(f): continue
        H, cH = havel_substitute(G, c, *e); graphs.append(('TW2', *havel_substitute(H, cH, *f)))
    G, c = diamond_expand(G, c, *D[0])
H, cH = havel_substitute(K4, {0: 0, 1: 1, 2: 2, 3: 3}, 0, 1); graphs.append(('TW1(K4)', H, cH))
graphs.append(('H1', *havel_substitute(H, cH, 2, 3)))
patched = []
for name, G, c in graphs:
    for t in range(3):
        threes = [u for u in G if G.degree(u) == 3]; random.shuffle(threes); ch = []
        for u in threes:
            if all(not G.has_edge(u, w) for w in ch): ch.append(u)
        H, cH = G, c
        for v in ch[:random.randrange(1, 3)]: H, cH = apply_patch(H, cH, v)
        if H.number_of_nodes() <= 45: patched.append((name + '+patch', H, cH))
res = [(nm, H.number_of_nodes(), *face_tame(nx.convert_node_labels_to_integers(H))) for nm, H, _ in graphs + patched]
for r in res: print(*r)
print('graphs', len(res), 'ALL FACE-TAME:', all(r[2] for r in res))
