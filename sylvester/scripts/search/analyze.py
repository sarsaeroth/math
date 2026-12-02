#!/usr/bin/env python3
"""Collect searchC results; counts, square hits, random-map comparison.
Also compares with search B (seed s_1=2) over the same range as a control."""
import glob, math, re, collections
def load(pattern):
    hits, segs = [], []
    for fn in glob.glob(pattern):
        if fn.endswith('.tmp'): continue
        for line in open(fn):
            if line.startswith('# SEG'):
                f = line.split(); segs.append((int(f[2]), int(f[3]), int(f[4])))
            elif not line.startswith('#'):
                f = line.split(); hits.append(tuple(int(x) for x in f[:4]) if len(f) >= 4 else (int(f[0]), int(f[1]), int(f[2])))
    return sorted(hits), sorted(segs)
H, S = load('results/C_*.txt')
# contiguous covered range
S.sort(); hi = 0
for a, b, n in S:
    if a <= hi: hi = max(hi, b)
covered = hi
H = [h for h in H if h[0] < covered]
print(f"covered: all odd primes p < {covered:,}  (primes tested: {sum(n for a,b,n in S if b<=covered):,})")
print("hits (p | some C_k):", len(H))
sq = [h for h in H if h[2] == 0]
print("SQUARE hits (p^2 | C_k):", sq if sq else "none")
print("by residue mod 3:", collections.Counter(h[0] % 3 for h in H))
# random-map comparison: expected #hits ~ c * sum_{p≡1 (3), p<X} p^{-1/2}
from sympy import primerange
decades = [10**e for e in range(3, 13) if 10**e <= covered] + ([covered] if covered not in [10**e for e in range(13)] else [])
print("\n   X        hits   sum_{p=1(3),p<X} p^-1/2   ratio c   sqrt(2pi)-pred  sum_{hits} 1/p")
# compute sum p^-1/2 over p≡1 mod 3 by prime-counting approx for large X, exact up to 1e8
def S_half(X):
    if X <= 10**8:
        return sum(p ** -0.5 for p in primerange(7, X) if p % 3 == 1)
    # exact to 1e8 plus integral approximation li-type: 1/2 * ∫ t^-1/2 / log t dt
    s = S_half(10**8); a = 10**8; n = 2000; h = (X - a) / n
    s += sum(0.5 * (a + (i + .5) * h) ** -0.5 / math.log(a + (i + .5) * h) * h for i in range(n))
    return s
cache = {}
for X in sorted(set(decades)):
    if X not in cache: cache[X] = S_half(X)
    nh = sum(1 for h in H if h[0] < X)
    print(f"{X:>13,} {nh:7d} {cache[X]:16.2f} {nh/cache[X]:12.3f} {math.sqrt(2*math.pi)*cache[X]:14.1f} {sum(1/h[0] for h in H if h[0]<X):12.5f}")
print("\nhits by k (k<=10):", sorted(collections.Counter(h[1] for h in H if h[1] <= 10).items()))
print("max k/sqrt(p):", max(h[1] / math.sqrt(h[0]) for h in H))
# control: search B (seed 2) over the same range
B, SB = load('resultsB/B_*.txt')
hiB = 0
for a, b, n in sorted(SB):
    if a <= hiB: hiB = max(hiB, b)
X = min(covered, hiB)
print(f"\ncontrol (seed 2, search B) p<{X:,}: hits={sum(1 for h in B if h[0]<X and h[0]>3)}, "
      f"critical hits={sum(1 for h in H if h[0]<X and h[0]>3)}")
print("expected # square hits among found hits (sum 1/p, q uniform):", sum(1/h[0] for h in H if h[0] > 3))
print("expected # square hits with p >= X (tail ~ c * ∫ t^-3/2/(2 log t)):",
      (len(H)/cache[max(cache)]) * 0.5 * 2 / (math.sqrt(covered) * math.log(covered)))
