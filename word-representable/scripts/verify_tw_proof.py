"""Mechanical check of the inductive proof that TW, TW1, TW2 graphs are WR.
Colourings are built exactly as in the proof (no search), then the colour-order orientation
is checked for shortcuts by brute force (all directed paths with a closing arc)."""
import sys, itertools
sys.path.insert(0, '.')
import networkx as nx
from havel import H0_EDGES

def check_semi_transitive(G, col):
    D = nx.DiGraph([(u, v) if col[u] < col[v] else (v, u) for u, v in G.edges()])
    assert all(col[u] != col[v] for u, v in G.edges()), 'improper'
    for u, v in D.edges():
        for p in nx.all_simple_paths(D, u, v):
            if len(p) >= 4 and not all(D.has_edge(p[i], p[j]) for i in range(len(p)) for j in range(i+1, len(p))):
                return False
    return True

def diamond_expand(G, col, x, y, split_first=True):
    """Lemma B: delete xy, add triangle a,b,z with x~a,b and y~z; colour z=c(x)."""
    n = max(G) + 1; a, b, z = n, n + 1, n + 2
    H = G.copy(); H.remove_edge(x, y)
    H.add_edges_from([(a, b), (a, z), (b, z), (x, a), (x, b), (y, z)])
    c = dict(col); c[z] = col[x]
    rest = [k for k in range(4) if k != col[x]]
    c[a], c[b] = rest[0], rest[1]
    return H, c

def havel_substitute(G, col, x, y):
    """Lemma C: replace edge xy by H0 with u=x, v=y; colour H0 properly given c(x)!=c(y) by brute force over 4 colours."""
    n = max(G) + 1
    names = {'q': x, 'r': y}
    for k, v in enumerate('abcdef'): names[v] = n + k
    H = G.copy(); H.remove_edge(x, y)
    H.add_edges_from((names[s], names[t]) for s, t in H0_EDGES)
    inner = [names[v] for v in 'abcdef']
    for cols in itertools.product(range(4), repeat=6):
        c = dict(col); c.update(zip(inner, cols))
        if all(c[u] != c[v] for u, v in H.edges()): return H, c
    raise RuntimeError

def diamond_edges(G):
    return [(u, v) for u, v in G.edges() if len(set(G[u]) & set(G[v])) == 2]

# Base: Moser spindle = K4 diamond-expanded; colour by searching once (base case of the proof)
K4 = nx.complete_graph(4)
from colour_orient import colour_orientation
M, _ = diamond_expand(K4, {0: 0, 1: 1, 2: 2, 3: 3}, 0, 1)
cM = colour_orientation(M)
assert cM and check_semi_transitive(M, cM)
results = []
G, c = M, cM
for step in range(8):                      # TW graphs n = 7, 10, ..., 31
    results.append(('TW', G.number_of_nodes(), check_semi_transitive(G, c)))
    D = diamond_edges(G)
    for e in D:                            # TW1
        H, cH = havel_substitute(G, c, *e)
        results.append(('TW1', H.number_of_nodes(), check_semi_transitive(H, cH)))
    for e, f in itertools.combinations(D, 2):   # TW2
        if set(e) & set(f): continue
        H, cH = havel_substitute(G, c, *e); H, cH = havel_substitute(H, cH, *f)
        results.append(('TW2', H.number_of_nodes(), check_semi_transitive(H, cH)))
    x, y = D[0]
    G, c = diamond_expand(G, c, x, y)
# K4-based TW1, TW2 (incl. Havel's H1): colour replaced edges {0,1} and {2,3}
col = {0: 0, 1: 1, 2: 2, 3: 3}
H, cH = havel_substitute(K4, col, 0, 1); results.append(('TW1 from K4', H.number_of_nodes(), check_semi_transitive(H, cH)))
H, cH = havel_substitute(H, cH, 2, 3); results.append(('TW2 from K4 (Havel H1)', H.number_of_nodes(), check_semi_transitive(H, cH)))
for r in results: print(*r)
print('ALL SEMI-TRANSITIVE:', all(r[2] for r in results))
