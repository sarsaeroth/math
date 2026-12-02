# Claim tested: excess := S_t(L) - (k-1) f <= min(f, k t - (k-1) f + sqrt(t (f-t)(f-1))) for t < f,
# on random pure complexes (k = 3, 4), all t.
import numpy as np, itertools, random
from math import sqrt
def gram(fam):
    f = len(fam); M = np.zeros((f, f))
    for a in range(f):
        for b in range(f):
            A, B = fam[a], fam[b]
            if a == b: M[a, b] = len(A)
            elif len(set(A) & set(B)) == len(A) - 1:
                x = (set(A) - set(B)).pop(); y = (set(B) - set(A)).pop()
                M[a, b] = (-1) ** (A.index(x) + B.index(y))
    return M
def bvec(F, idx):
    v = np.zeros(len(idx))
    for p, x in enumerate(F):
        v[idx[tuple(y for y in F if y != x)]] += (-1) ** p
    return v
random.seed(3); worst = -1e9; gramerr = 0
for trial in range(3000):
    k = random.choice([3, 4]); n = random.randint(k + 1, 8)
    allF = list(itertools.combinations(range(n), k)); p = random.random()
    fam = [F for F in allF if random.random() < p]
    if len(fam) < 2: continue
    f = len(fam)
    idx = {G: i for i, G in enumerate(itertools.combinations(range(n), k - 1))}
    B = np.array([bvec(F, idx) for F in fam])
    lam = np.sort(np.linalg.eigvalsh(B.T @ B))[::-1]
    mu = np.sort(np.linalg.eigvalsh(gram(fam)))[::-1]
    gramerr = max(gramerr, abs(np.sort(np.linalg.eigvalsh(B @ B.T))[::-1][:f] - mu).max())
    for t in range(1, f):
        ex = lam[:t].sum() - (k - 1) * f
        h = k * t - (k - 1) * f + sqrt(t * (f - t) * (f - 1))
        worst = max(worst, ex - min(f, h))
print("max(excess - bound) =", worst, " gram/L spectrum mismatch =", gramerr)
