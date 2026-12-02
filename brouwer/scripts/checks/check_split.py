# Claims tested on random pure complexes (k = 3, 4, 5), all t:
#  (1) S_t(L) <= f + C(t,2) + sqrt(k(k-1) t f)
#  (2) sum of t largest face degrees <= f + C(t,2)
#  (3) Abebe: S_t <= (k-1) f + C(t+k-1, k)
import numpy as np, itertools, random
from math import comb, sqrt
def bvec(F, idx):
    v = np.zeros(len(idx))
    for p, x in enumerate(F):
        v[idx[tuple(y for y in F if y != x)]] += (-1) ** p
    return v
random.seed(7); w1 = w2 = w3 = -1e9
for trial in range(2500):
    k = random.choice([3, 4, 5]); n = random.randint(k + 1, 9 if k == 3 else 8)
    allF = list(itertools.combinations(range(n), k)); p = random.random() ** 2
    fam = [F for F in allF if random.random() < p]
    if not fam: continue
    f = len(fam)
    idx = {G: i for i, G in enumerate(itertools.combinations(range(n), k - 1))}
    Bm = np.array([bvec(F, idx) for F in fam]); L = Bm.T @ Bm
    lam = np.sort(np.linalg.eigvalsh(L))[::-1]; d = np.sort(np.diag(L))[::-1]
    for t in range(1, len(lam) + 1):
        S = lam[:t].sum()
        w1 = max(w1, S - (f + comb(t, 2) + sqrt(k*(k-1)*t*f)))
        w2 = max(w2, d[:t].sum() - (f + comb(t, 2)))
        w3 = max(w3, S - ((k-1)*f + comb(t+k-1, k)))
print("max violations: (1)", w1, " (2)", w2, " (3) Abebe", w3)
