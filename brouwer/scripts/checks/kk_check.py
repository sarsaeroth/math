# Check: g_k(t) = t + KK_k(t), KK_k(t) = max{|D| : D k-family, |shadow D| <= t},
# computed with colex initial segments (Kruskal-Katona: colex segments minimize shadow).
import itertools
from math import comb
from cascade import g
def colex(n,k):
    return sorted(itertools.combinations(range(n),k), key=lambda s: s[::-1])
for k in (2,3,4,5):
    n=12 if k<5 else 11
    C=colex(n,k); sh=set(); shad=[0]
    for S in C:
        for p in range(k): sh.add(S[:p]+S[p+1:])
        shad.append(len(sh))
    # shad[m] = min shadow of m k-sets (KK), nondecreasing
    bad=0; T=comb(n-1,k-1)
    for t in range(1,T+1):
        KK=max(m for m in range(len(shad)) if shad[m]<=t)
        if g(t,k)!=t+KK: bad+=1; print("mismatch",k,t,g(t,k),t+KK)
    print(f"k={k}: t=1..{T}, mismatches={bad}")
