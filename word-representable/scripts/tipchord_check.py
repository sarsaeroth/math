import os
"""Direct check (no search) of the patch-tip chord recipe (REPORT.md, Lemma T).
T-step at the middle edge xy of a diamond (x,y,w,w2): delete xy, add a,b,z with xa,xb,ab,az,bz,zy;
colours c(z)=c(x), c(a)=c(y), c(b)=c(w2).  Then z (nbrs a,b,y) is replaced by a critical patch P coloured:
B-side (tips etc.) = c(x) except tip(a,y) = c(w); A-side interior = c(y).  Add the chord x - tip(a,y).
Verified: proper, no bad 4-cycle (so colour order is semi-transitive), every face <= 3 colours, 5 triangles."""
import sys, random, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
from good_colour_test import four_cycles, BAD
from audit_nt import is_wr_compact
random.seed(7)

def faces_of(G):
    ok, emb = nx.check_planarity(G); assert ok
    seen, F = set(), []
    for u, v in emb.edges():
        if (u, v) not in seen: F.append(emb.traverse_face(u, v, seen))
    return F

def good(G, c):
    adj = {v: set(G[v]) for v in G}
    if any(c[u] == c[v] for u, v in G.edges()): return 'improper'
    for cyc in four_cycles(adj):
        a, b, cc, d = cyc
        if b in adj[d] and a in adj[cc]: continue
        if tuple(c[v] for v in cyc) in BAD: return ('bad', cyc)
    return True

def tame(c, faces):
    return all(len({c[v] for v in f}) <= 3 for f in faces)

def diamonds(G):
    out = []
    for x, y in G.edges():
        cn = sorted(set(G[x]) & set(G[y]))
        if len(cn) == 2 and not G.has_edge(*cn): out.append((x, y, cn[0], cn[1]))
    return out

def tstep(G, c, x, y, w, w2):
    H = G.copy(); n = max(H) + 1; a, b, z = n, n + 1, n + 2
    H.remove_edge(x, y); H.add_edges_from([(x, a), (x, b), (a, b), (a, z), (b, z), (z, y)])
    c = dict(c); c[z] = c[x]; c[a] = c[y]; c[b] = c[w2]
    return H, c, (a, b, z)

QUADS = []
for line in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'cert_data', 'quads_c3.txt')):
    _, rest = line.split(None, 1)
    Q = nx.Graph()
    for i_, nb in enumerate(rest.strip().split(',')):
        for ch in nb: Q.add_edge(i_, ord(ch) - 97)
    QUADS.append(Q)
PATCH_SIZES = {}

def random_critical_patch():
    """Q - v for a 3-connected quadrangulation Q and a degree-3 vertex v; X,Y,Z = N(v); kept only if every
    4-cycle of Q - v is a face and tips have degree >= 3 (critical patch)."""
    while True:
        Q = random.choice(QUADS)
        v = random.choice([u for u in Q if Q.degree(u) == 3])
        X, Y, Z = list(Q[v])
        P0 = Q.copy(); P0.remove_node(v)
        tips = {}
        for (p, q) in ((X, Y), (Y, Z), (Z, X)):
            cn = (set(Q[p]) & set(Q[q])) - {v}
            if len(cn) != 1: break
            tips[p, q] = cn.pop()
        else:
            if len(four_cycles({u: set(P0[u]) for u in P0})) != Q.number_of_nodes() - 5: continue
            if any(P0.degree(u) < 3 for u in P0 if u not in (X, Y, Z)): continue
            names = {X: 'X', Y: 'Y', Z: 'Z', tips[X, Y]: 'tXY', tips[Y, Z]: 'tYZ', tips[Z, X]: 'tZX'}
            P = nx.relabel_nodes(P0, lambda u: names.get(u, ('p', u)))
            PATCH_SIZES[P.number_of_nodes()] = PATCH_SIZES.get(P.number_of_nodes(), 0) + 1
            return P

def patch_and_chord(G, c, x, y, w, a, b, z, w2=None):
    """patch z (nbrs a,b,y) with X=a, Y=y, Z=b; special tip tXY = tip(a,y)."""
    P = random_critical_patch(); n = max(G) + 1
    names = {'X': a, 'Y': y, 'Z': b}
    for u in P:
        if u not in names: names[u] = n; n += 1
    H = G.copy(); H.remove_node(z); H.add_edges_from((names[p], names[q]) for p, q in P.edges())
    side = nx.bipartite.color(P); col = {v: c[v] for v in H if v in c}
    for u in P:
        if u in ('X', 'Y', 'Z'): continue
        col[names[u]] = c[y] if side[u] == side['X'] else c[x]
    t = names['tXY']; col[t] = c[w]
    H.add_edge(x, t)
    # faces changed or created (embedding-free list): patch 4-cycles, triangle x a t, 4-face x t y w,
    # and (if w2 given) the face x b tip(b,y) y w2.  All other faces of K keep their colour sets.
    Pn = H.subgraph(names.values())
    fl = [list(cy) for cy in four_cycles({v: set(Pn[v]) for v in Pn})] + [[x, a, t], [x, t, y, w]]
    if w2 is not None: fl.append([x, b, names['tYZ'], y, w2])
    assert all(H.has_edge(f[i], f[(i + 1) % len(f)]) for f in fl for i in range(len(f)))
    return H, col, tame(col, fl)

moser = nx.Graph([('h','a1'),('h','b1'),('a1','b1'),('a1','t1'),('b1','t1'),('t1','t2'),('t2','a2'),('t2','b2'),('a2','b2'),('h','a2'),('h','b2')])
lab = {v: i for i, v in enumerate(['h','a1','b1','t1','t2','a2','b2'])}
M = nx.relabel_nodes(moser, lab)
cols = [dict(zip(range(7), [0, 2, 1, 0, 1, 2, 3])),      # Lemma E colouring
        dict(zip(range(7), [0, 1, 3, 0, 1, 2, 3]))]      # colouring used for the Moser-base gap
for c in cols: assert good(M, c) is True
total = fails = 0
# (1) Moser base gap: patch t1 (nbrs a1,b1,t2), chord h - tip(a1,t2), second colouring; w = a2
for trial in range(40):
    H, col, tm = patch_and_chord(M, cols[1], 0, 4, 5, 1, 2, 3, 6)
    r = good(H, col) if tm else 'untame'; total += 1
    tri = sum(nx.triangles(H).values()) // 3
    if r is not True or tri != 5: fails += 1; print('FAIL moser', r, tri)
# (2) T-steps: random sequences of recipe expansions, then final expansion (both orientations, both sides) + patch + chord
for base in cols:
    for trial in range(60):
        G, c = M.copy(), dict(base)
        for s in range(random.randrange(0, 4)):
            x, y, w, w2 = random.choice(diamonds(G))
            if random.random() < .5: x, y = y, x
            if random.random() < .5: w, w2 = w2, w
            G, c, _ = tstep(G, c, x, y, w, w2)
            assert good(G, c) is True
        for x, y, w, w2 in diamonds(G):
            for (xx, yy) in ((x, y), (y, x)):
                for (u, u2) in ((w, w2), (w2, w)):
                    # face 1 = (xx, a, z, yy, u) must be on the side of u: a is whichever of a,b; by symmetry of the
                    # construction a,b are interchangeable, so (u,u2) both orders cover tip(a,y) and tip(b,y).
                    G1, c1, (a, b, z) = tstep(G, c, xx, yy, u, u2)
                    H, col, tm = patch_and_chord(G1, c1, xx, yy, u, a, b, z, u2)
                    r = good(H, col) if tm else 'untame'; total += 1
                    if H.number_of_nodes() <= 22 and not is_wr_compact(H): r = 'nonWR?!'
                    tri = sum(nx.triangles(H).values()) // 3
                    if r is not True or tri != 5: fails += 1; print('FAIL', r, tri)
print('graphs checked', total, 'failures', fails, 'patch sizes used', sorted(PATCH_SIZES.items()))
