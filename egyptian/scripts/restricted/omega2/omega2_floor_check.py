# Independent (numpy) re-check of the floor of a star base from its star file (written by
# omega2_floor_stars.py): items = pairs Q/(uv) in V0 = primes <= y and the star weights w (re-derived
# exactly from r and U).  Floor z*: truncated bitset on [0, M]; extension lemma from the smallest items
# (S_k gap-free on [z, sigma_k - z] and a_{j+1} <= sigma_j - 2z + 1 for all j >= k).
# usage: python3 omega2_floor_check.py y starfile M
import sys
from math import prod
from itertools import combinations
import numpy as np
from sympy import primerange, isprime
y = int(sys.argv[1]); F = sys.argv[2]; M = int(sys.argv[3])
V0 = list(primerange(2, y + 1)); Q = prod(V0)
items = [Q // (a * b) for a, b in combinations(V0, 2)]; cent = set()
for l in open(F):
    t = list(map(int, l.split())); r, U = t[0], t[2:]
    PU = prod(U); NU = sum(PU // u for u in U)
    assert NU % r == 0 and isprime(r) and r not in V0 and r not in cent
    cent.add(r); items.append((Q // PU) * (NU // r))
items.sort(); sig = sum(items)
def sums(its, top):
    S = np.zeros(top + 1, dtype=bool); S[0] = True
    for x in its:
        if x <= top: S[x:] |= S[:top + 1 - x].copy()
    return S
S = sums(items, M); miss = np.nonzero(~S)[0]; z = int(miss[-1]) + 1
assert z < M // 2
acc = 0; k = 0
while acc < 4 * M: acc += items[k]; k += 1
T = sums(items[:k], acc)
assert T[z:acc - z + 1].all()
sj = acc
for j in range(k, len(items)):
    assert items[j] <= sj - 2 * z + 1, j
    sj += items[j]
print(f"y={y}: {len(cent)} stars; floor z* = {z} (z*-1 missing), gamma = {z}/{Q} = {z/Q:.4e}; sigma/Q = {sig/Q:.6f}")
