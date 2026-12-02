"""Lemma D check: patches (random quadrangulated hexagonal disks) on non-adjacent degree-3 vertices
of Pl4,4f graphs, coloured exactly as in the proof; verify colour-order orientation is semi-transitive."""
import sys, random, itertools
sys.path.insert(0, '.')
import networkx as nx
from verify_tw_proof import check_semi_transitive, diamond_expand, havel_substitute, diamond_edges
from colour_orient import colour_orientation
random.seed(1)

def random_patch(k):
    """hexagon X z' Y x' Z y' (X,Y,Z placeholders) + centre w adjacent to x',y',z'; then k random
    4-face splits: new vertex inside face a-b-c-d adjacent to a and c."""
    P = nx.Graph([('X',"z'"),("z'",'Y'),('Y',"x'"),("x'",'Z'),('Z',"y'"),("y'",'X'),('w',"x'"),('w',"y'"),('w',"z'")])
    faces = [['X',"z'",'w',"y'"], ['Y',"x'",'w',"z'"], ['Z',"y'",'w',"x'"]]
    for i in range(k):
        f = faces.pop(random.randrange(len(faces)))
        r = random.randrange(2); a, b, c, d = f[r:] + f[:r]
        u = ('p', i); P.add_edges_from([(u, a), (u, c)])
        faces += [[a, b, c, u], [c, d, a, u]]
    return P

def apply_patch(G, col, v):
    x, y, z = list(G[v])
    P = random_patch(random.randrange(0, 12))
    n = max(k for k in G if isinstance(k, int)) + 1
    names = {'X': x, 'Y': y, 'Z': z}
    for u in P:
        if u not in names: names[u] = n; n += 1
    H = G.copy(); beta = col[v]; H.remove_node(v)
    H.add_edges_from((names[a], names[b]) for a, b in P.edges())
    side = nx.bipartite.color(P)                      # X,Y,Z share a side
    c = {u: col[u] for u in H if u in col}
    alpha = next(k for k in range(4) if k != beta)
    for u in P:
        if u in ('X', 'Y', 'Z'): continue
        c[names[u]] = beta if side[u] != side['X'] else alpha
    return H, c

bases = []
K4 = nx.complete_graph(4)
M, _ = diamond_expand(K4, {0: 0, 1: 1, 2: 2, 3: 3}, 0, 1)
G, c = M, colour_orientation(M)
for step in range(4):
    bases.append(('TW', G, c))
    D = diamond_edges(G)
    bases.append(('TW1', *havel_substitute(G, c, *D[0])))
    G, c = diamond_expand(G, c, *D[0])
H, cH = havel_substitute(K4, {0: 0, 1: 1, 2: 2, 3: 3}, 0, 1); bases.append(('TW1(K4)', H, cH))
H, cH = havel_substitute(H, cH, 2, 3); bases.append(('H1', H, cH))
ok = True; count = 0
for name, G, c in bases:
    for trial in range(15):
        threes = [u for u in G if G.degree(u) == 3]
        random.shuffle(threes)
        chosen = []
        for u in threes:                               # non-adjacent 3-vertices
            if all(not G.has_edge(u, w) for w in chosen): chosen.append(u)
        chosen = chosen[:random.randrange(1, 4)]
        H, cH = G, c
        for v in chosen:
            H, cH = apply_patch(H, cH, v)
        t = sum(nx.triangles(H).values()) // 3
        good = check_semi_transitive(H, cH) if H.number_of_nodes() <= 40 else None
        count += 1; ok &= (good is not False) and t == 4; skipped = globals().get("skipped", 0) + (good is None); globals()["skipped"] = skipped
        if good is False or t != 4: print('FAIL', name, len(chosen), H.number_of_nodes(), t)
print("patched graphs checked:", count, "| skipped (>40 vertices):", globals().get("skipped", 0), '| all 4-triangle and semi-transitive:', ok)
