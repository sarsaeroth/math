# sanity check of the avoidance lemma: for x = x*_j (j=k-1), every e=(y-O1)/2 (y odd-count sum of odd k-items <= N) lies in G_x=<T_j \ {x}>
import numpy as np, sys
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from math import prod
from itertools import combinations
from sympy import primerange
from bk import items_k
ODD=list(primerange(3,400))
XS={2:21,3:165,4:1995,5:25935,6:None,7:10140585}
B={2:97,3:1142,4:18311,5:319478,6:7088647,7:179871623}
for j in range(2,8):
    b=B[j]; x=XS[j]; it=[int(v) for v in open(f"{sys.argv[1]}/it{j}.txt") if int(v)<=b]
    G=np.zeros(b+1,bool); G[0]=True
    for v in it:
        if v==x or G[v]: continue
        sh=v
        while sh<=b: G[sh:]|=G[:b+1-sh]; sh*=2
    k=j+1; O1=prod(ODD[:k]); N=O1+2*b; Y=items_k(k,N,odd=True)
    sums=[y for y in Y]+[sum(c) for c in combinations(Y,3) if sum(c)<=N]
    es=[(y-O1)//2 for y in sums]
    print(j, len(es), "all e in G_x:", all(G[e] for e in es))
