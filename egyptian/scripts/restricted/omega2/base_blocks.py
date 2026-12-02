import numpy as np, sys
from itertools import combinations
from math import prod
from sympy import primerange
n=int(sys.argv[1]); N=n+3
ps=list(primerange(2,100))[:N]; P=prod(ps)
items=sorted(P//prod(c) for c in combinations(ps,3))   # products of n of the first n+3 primes
sig=sum(items)
bits=np.zeros(sig+1,dtype=bool); bits[0]=True
for x in items: bits[x:] |= bits[:sig+1-x]
mid=sig//2; z=np.nonzero(~bits[:mid])[0]; lo=int(z[-1])+1 if len(z) else 0
print(f"n={n}: sigma={sig}, block starts at {lo}, lo/sigma={lo/sig:.6f}, lo/P (normalized)={lo/P:.6f}, e3={sig/P:.5f}", flush=True)
