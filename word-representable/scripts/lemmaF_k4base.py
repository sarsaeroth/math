"""Lemma F for the two K4-based Pl4,4f graphs (TW1 on K4, Havel's H1), in every plane embedding.
Embeddings: networkx embedding, then all combinations of flipping each quasi-edge gadget across its
2-cut {q,r} (reverse rotations inside the gadget, reverse the gadget block at q and r)."""
import sys, itertools, io, contextlib
sys.path.insert(0, '.')
import networkx as nx
with contextlib.redirect_stdout(io.StringIO()):
    from verify_tw_proof import havel_substitute
    import lemmaF_check as LC

def flip(emb, inner, q, r):
    E = nx.PlanarEmbedding()
    rot = {v: list(emb.neighbors_cw_order(v)) for v in emb}
    for v in inner: rot[v] = rot[v][::-1]
    for t in (q, r):
        L = rot[t]; idx = [i for i, u in enumerate(L) if u in inner]
        # gadget neighbours of a terminal form one contiguous block (possibly wrapping); reverse it
        n = len(L)
        k = next(i for i in range(n) if L[i] in inner and L[i - 1] not in inner)
        block = [L[(k + j) % n] for j in range(len(idx))]
        for j, u in enumerate(reversed(block)): L[(k + j) % n] = u
        rot[t] = L
    for v in rot:
        prev = None
        for u in rot[v]:
            E.add_half_edge_cw(v, u, prev) if prev is not None else E.add_half_edge_first(v, u)
            prev = u
    E.check_structure()
    return E

def faces_of(E):
    seen, out = set(), []
    for u, v in E.edges():
        if (u, v) not in seen: out.append(E.traverse_face(u, v, mark_half_edges=seen))
    return out

K4 = nx.complete_graph(4)
H, c = havel_substitute(K4, {0: 0, 1: 1, 2: 2, 3: 3}, 0, 1)
g1 = set(H) - set(K4)
H2, c2 = havel_substitute(H, c, 2, 3)
g2 = set(H2) - set(H)
total = 0
for name, G, gadgets in (('TW1(K4)', H, [(g1, 0, 1)]), ('H1', H2, [(g1, 0, 1), (g2, 2, 3)])):
    ok, emb = nx.check_planarity(G)
    for mask in itertools.product((0, 1), repeat=len(gadgets)):
        E = emb
        for m, (inner, q, r) in zip(mask, gadgets):
            if m: E = flip(E, inner, q, r)
        F = faces_of(E)
        LC.V.faces = lambda GG, F=F: F       # make the checker use this embedding's faces
        before = LC.fails
        # reuse the per-graph loop of lemmaF_check
        LC.V.graphs, LC.V.patched = [(name, G, None)], []
        import importlib
        fails = 0
        for f in F:
            L = len(f)
            for i in range(L):
                c1, c2_ = f[i], f[(i + 1) % L]
                s, x, new = LC.base(G); LC.tame(s, x, new, F)
                if L == 5:
                    o = f[(i + 3) % L]
                    for k in range(4): s.add_clause([-x(o, k)] + [x(v, k) for v in f if v != o])
                others = [v for v in f if v not in (c1, c2_)]
                for rr in (set(G[c1]) & set(G[c2_])) - set(f):
                    for a, b in LC.OPP:
                        for k in range(4):
                            s.add_clause([-x(c1, a), -x(c2_, b), -x(rr, k)] + [x(v, k) for v in others])
                okk = s.solve(); s.delete(); total += 1
                if not okk: fails += 1; print('FAIL d', name, mask, f, i)
                if L == 5:
                    c3 = f[(i + 2) % L]
                    if set(G[c1]) & set(G[c3]) == {c2_}:
                        s, x, new = LC.base(G, (c1, c3)); LC.tame(s, x, new, F)
                        for k in range(4): s.add_clause([-x(c1, k), -x(c3, k)])
                        okk = s.solve(); s.delete(); total += 1
                        if not okk: fails += 1; print('FAIL e', name, mask, f, i)
        print(name, 'flips', mask, 'faces', sorted(len(f) for f in F), 'failures', fails)
print('placements checked', total)
