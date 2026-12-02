"""For Naidu pairs (G, G') from sm_dual.g (D(G) ~ D(G') braided, K), compare invariants of A."""
import glob
from sm_analyze import load, invariants
data = load(sorted(glob.glob('sm_data/arr_[abc].txt')))
pairs = set()
for f in glob.glob('sm_data/dual_*.txt'):
    for line in open(f):
        n, i, h, j = map(int, line.split())
        pairs.add((n, min(i, j), max(i, j)))
stats = {}
diffCE = []
for n, i, j in sorted(pairs):
    A = invariants(n, data[(n, i)]); B = invariants(n, data[(n, j)])
    assert A['FPT'] == B['FPT'] and A['RANK'] == B['RANK'], (n, i, j)
    key = tuple(k for k in ['CE', 'AB', 'ABT'] if A[k] != B[k])
    stats[key] = stats.get(key, 0) + 1
    if 'CE' in key: diffCE.append((n, i, j))
print(len(pairs), 'Naidu pairs; all have equal FPT and rank (consistency check passed)')
print('which invariants differ:', stats)
print('pairs with different class equations:', diffCE)
