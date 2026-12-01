"""Tip-created chord placements on patched K4-based Pl4,4f graphs (TW1 on K4, Havel's H1), all embeddings.
Patch = minimal patch (hexagon + hub on the A side). Colouring restricted to the Lemma D / D' form:
tips t1,t2 equal (beta); free tip t equal to beta unless its two boundary neighbours share colour alpha;
hub = alpha (= that common colour when t is free, otherwise any colour != beta). Such colourings extend
to arbitrary patches by the Lemma D / D' argument."""
import sys, itertools, io, contextlib
sys.path.insert(0, '.')
import networkx as nx
with contextlib.redirect_stdout(io.StringIO()):
    import lemmaF_k4base as KB
    import lemmaF_check as LC
total = fails = 0
for name, G0, gadgets in (('TW1(K4)', KB.H, [(KB.g1, 0, 1)]), ('H1', KB.H2, [(KB.g1, 0, 1), (KB.g2, 2, 3)])):
    ok, emb0 = nx.check_planarity(G0)
    for mask in itertools.product((0, 1), repeat=len(gadgets)):
        E = emb0
        for m, (inner, q, r) in zip(mask, gadgets):
            if m: E = KB.flip(E, inner, q, r)
        F0 = KB.faces_of(E)
        for v in [u for u in G0 if G0.degree(u) == 3]:
            nb = list(G0[v])
            for f in F0:
                if v not in f or len(f) != 5: continue
                j = f.index(v); u1, u2 = f[j - 1], f[(j + 1) % 5]; u3 = (set(nb) - {u1, u2}).pop()
                for side in (0, 1):
                    ua, ub = (u1, u2) if side == 0 else (u2, u1)
                    c1 = f[(j - 2) % 5] if side == 0 else f[(j + 2) % 5]
                    if not (G0.has_edge(c1, u3) and not G0.has_edge(c1, ub)): continue
                    # build patched graph with minimal patch; free tip 't' between ua,ub
                    G = G0.copy(); G.remove_node(v)
                    G.add_edges_from([('t', ua), ('t', ub), ('t1', ub), ('t1', u3), ('t2', u3), ('t2', ua),
                                      ('h', 't'), ('h', 't1'), ('h', 't2')])
                    F = []
                    for g in F0:
                        if v in g:
                            k = g.index(v); p, qq = g[k - 1], g[(k + 1) % len(g)]
                            s = {frozenset((ua, ub)): 't', frozenset((ub, u3)): 't1', frozenset((u3, ua)): 't2'}[frozenset((p, qq))]
                            g = g[:k] + [s] + g[k + 1:]
                        F.append(g)
                    F += [[ua, 't', 'h', 't2'], [ub, 't1', 'h', 't'], [u3, 't2', 'h', 't1']]
                    idx = {w: i for i, w in enumerate(G)}
                    X = lambda w, k: LC.base.__globals__ and (1 + 4 * idx[w] + k)
                    found = False
                    for beta, tcol, alpha in itertools.product(range(4), repeat=3):
                        s, x, new = LC.base(G, (c1, 't')); LC.tame(s, x, new, F)
                        assume = [X('t1', beta), X('t2', beta), X('t', tcol), X('h', alpha)]
                        if tcol != beta:
                            assume += [X(ua, alpha), X(ub, alpha)]
                        if tcol == beta and alpha == beta: s.delete(); continue
                        if tcol == alpha: s.delete(); continue
                        assume.append(-X(c1, tcol))
                        if s.solve(assumptions=assume): found = True
                        s.delete()
                        if found: break
                    total += 1
                    if not found: fails += 1; print('FAIL', name, mask, v, f, c1)
print('tip-created placements on K4-based graphs', total, 'failures', fails)
