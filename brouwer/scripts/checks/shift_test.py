# Claim tested: combinatorial shifting S_{ij} (i<j) never decreases S_t(L) for any t,
# for graphs (k=2) and pure 2-complexes (k=3). L = boundary * boundary^T (down-up form).
import numpy as np, itertools, random, sys
def bvec(F, idx):
    v = np.zeros(len(idx))
    for p, x in enumerate(F):
        G = tuple(y for y in F if y != x); v[idx[G]] += (-1)**p
    return v
def spec(fam, n, k):
    if not fam: return np.zeros(1)
    idx = {G:i for i,G in enumerate(itertools.combinations(range(n), k-1))}
    B = np.array([bvec(F, idx) for F in fam])
    return np.sort(np.linalg.eigvalsh(B @ B.T))[::-1]
def shift(fam, i, j):
    S = set(fam); out = set()
    for F in fam:
        if j in F and i not in F:
            G = tuple(sorted((set(F) - {j}) | {i}))
            out.add(G if G not in S else F)
        else: out.add(F)
    return sorted(out)
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
worst = (0, None)
for trial in range(4000):
    k = random.choice([2, 3]); n = random.randint(4, 8 if k == 2 else 7)
    allF = list(itertools.combinations(range(n), k)); p = random.random()
    fam = [F for F in allF if random.random() < p]
    i, j = sorted(random.sample(range(n), 2))
    a = np.cumsum(spec(fam, n, k)); b = np.cumsum(spec(shift(fam, i, j), n, k))
    L = min(len(a), len(b)); d = (a[:L] - b[:L]).max()
    if d > worst[0]: worst = (d, (k, n, fam, i, j))
print("max decrease of some S_t under shifting:", worst[0])
if worst[1]: print(worst[1])
