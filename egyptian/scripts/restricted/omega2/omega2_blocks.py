import numpy as np
from itertools import combinations
from math import prod
from sympy import primerange
ps_all=list(primerange(2,200))
for n in range(2,9):
    ps=ps_all[:n+2]; P=prod(ps)
    items=sorted(P//(a*b) for a,b in combinations(ps,2))   # products of n of the first n+2 primes
    sig=sum(items)
    if sig>3e9: break
    bits=np.zeros(sig+1,dtype=bool); bits[0]=True
    for x in items: bits[x:]|=bits[:sig+1-x]
    mid=sig//2; z=np.nonzero(~bits[:mid])[0]; lo=int(z[-1])+1 if len(z) else 0
    print(f"omega=2, n={n}: #items={len(items)}, sigma={sig}, block from {lo} (lo/sigma={lo/sig:.4f}); e2={sig/P:.4f}; contains [sigma/6,5sigma/6]: {lo<=sig/6}", flush=True)
