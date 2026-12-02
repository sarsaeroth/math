# omega=3: L_{n+4}(n+1) = A + p*L_{n+3}(n), A = subset sums of {P_{n+3}/(p_i p_j)}, p = p_{n+4}.
# ell_{n+1} = ell_n + U_n/P_{n+4}; normalized elements 1/(p_i p_j p).
import math, sys
from itertools import combinations
from sympy import primerange
ps=list(primerange(2,3_000_000))
ell=951024/223092870      # exact base: L_9(6) block start, normalized by P_9 (n=6)
n0=6; NEX=int(sys.argv[1])
INF=float('inf')
for n in range(n0, NEX):
    p=ps[n+3]; base=ps[:n+3]
    Pm=1
    for q in base: Pm=Pm*q%p
    best=[INF]*p; best[0]=0.0
    elems=sorted(((1.0/(a*b*p)), Pm*pow(a*b,-1,p)%p) for a,b in combinations(base,2))
    # use only the smallest elements greedily until all residues covered (DP is exact over the chosen subset; any subset gives a valid upper bound)
    for w,r in elems:
        nb=best[:]
        for s in range(p):
            if best[s]<INF:
                t=(s+r)%p
                v=best[s]+w
                if v<nb[t]: nb[t]=v
        best=nb
        if INF not in best and len(elems)>200: break
    U=max(best)
    if U==INF: print("not covered",n); sys.exit()
    ell+=U
print(f"exact-ish steps to n={NEX-1}: ell = {ell:.6f}")
tail=0.0
for n in range(NEX, 20000):
    p=ps[n+3]; K=math.isqrt(4*p-3)+1
    # K smallest pair-elements 1/(p_i p_j p) with i<j<=n+3: take pairs among the largest primes
    big=ps[n+3-K-2:n+3]
    pairs=sorted(1.0/(a*b) for a,b in combinations(big,2))[:K]
    tail+=sum(pairs)/p
print(f"Olson tail n={NEX}..19999: {tail:.2e};  C3 <= {ell+tail:.6f}")
