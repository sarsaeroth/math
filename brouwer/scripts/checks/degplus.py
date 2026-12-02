# Claim tested: S_t(L) <= (sum of t largest (k-1)-face degrees) + (k-1) t, for graphs (k=2) and k=3.
import numpy as np, itertools, random, networkx as nx
def bvec(F, idx):
    v = np.zeros(len(idx))
    for p, x in enumerate(F):
        v[idx[tuple(y for y in F if y != x)]] += (-1) ** p
    return v
worst = (-1e9, None)
for n in range(2, 8):
    for G in nx.graph_atlas_g():
        if G.number_of_nodes() != n: continue
        L = nx.laplacian_matrix(G).toarray().astype(float)
        lam = np.sort(np.linalg.eigvalsh(L))[::-1]; d = np.sort(np.diag(L))[::-1]
        for t in range(1, n + 1):
            v = lam[:t].sum() - d[:t].sum() - t
            if v > worst[0]: worst = (v, ('graph', sorted(G.edges()), t))
print("graphs n<=7: max S_t - S_t(D) - t =", worst[0], worst[1])
random.seed(1); w3 = -1e9
for trial in range(1500):
    k = 3; n = random.randint(4, 8); allF = list(itertools.combinations(range(n), k))
    fam = [F for F in allF if random.random() < random.random()]
    if not fam: continue
    idx = {G: i for i, G in enumerate(itertools.combinations(range(n), k - 1))}
    Bm = np.array([bvec(F, idx) for F in fam]); L = Bm.T @ Bm
    lam = np.sort(np.linalg.eigvalsh(L))[::-1]; d = np.sort(np.diag(L))[::-1]
    for t in range(1, len(lam) + 1):
        w3 = max(w3, lam[:t].sum() - d[:t].sum() - (k - 1) * t)
print("k=3 random: max S_t - S_t(D) - 2t =", w3)
