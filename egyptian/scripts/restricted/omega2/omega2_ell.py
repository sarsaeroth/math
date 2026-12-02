# ell_{n+1} = ell_n + U_n/P_{n+3},  U_n = max_r min{a in A : a = r mod p_{n+3}},  A = subset sums of {P_{n+2}/p_i : i<=n+2}
# Normalized: elements a_i = 1/(p_i p_{n+3}) (real), residues P_{n+2}/p_i mod p_{n+3}.
import math, sys
from sympy import primerange
ps=list(primerange(2,3_000_000))
ell=30660298/223092870          # exact base: block of L_9(7) starts at 30660298, normalized by P_9
n0=7; NEX=int(sys.argv[1]) if len(sys.argv)>1 else 400
INF=float('inf'); total_exact=0.0
for n in range(n0, NEX):
    p=ps[n+2]                     # p_{n+3} (0-indexed ps[n+2])
    base=ps[:n+2]
    Pm=1
    for q in base: Pm=Pm*q%p
    best=[INF]*p; best[0]=0.0
    for q in base:
        r=Pm*pow(q,-1,p)%p; w=1.0/(q*p)
        nb=best[:]
        for s in range(p):
            if best[s]<INF:
                t=(s+r)%p
                if best[s]+w<nb[t]: nb[t]=best[s]+w
        best=nb
    U=max(best)
    if U==INF: print("residue not covered at n=",n); sys.exit()
    ell+=U; total_exact+=U
print(f"after exact steps n={n0}..{NEX-1}: ell = {ell:.6f}  (exact increments {total_exact:.6f})")
# rigorous tail for n >= NEX via Olson: K = min k with k^2+3 > 4p ; U_n <= sum of K largest 1/(p_i p) among i<=n+2 i.e. smallest elements -> largest p_i
tail=0.0
for n in range(NEX, len(ps)-3):
    p=ps[n+2]; K=math.isqrt(4*p-3)+1
    if K>n+2: print("Olson not applicable at",n); break
    tail+=sum(1.0/(ps[i]*p) for i in range(n+2-K, n+2))
# remaining infinite tail beyond len(ps): bound crudely by integral ~ sum 2*sqrt(p)/(p_n p) <= tiny
print(f"Olson tail (n={NEX}..{len(ps)-4}): {tail:.6f};  ell_inf <= {ell+tail:.6f} (+ negligible beyond p~3e6)")
