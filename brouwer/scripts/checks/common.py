import numpy as np, itertools, random
from math import comb
def cascade(t,j):
    out=[]; i=j
    while t>0 and i>=1:
        a=i
        while comb(a+1,i)<=t: a+=1
        out.append((a,i)); t-=comb(a,i); i-=1
    return out
def g(t,k):
    return sum(comb(a+1,i+1) for a,i in cascade(t,k-1))
def bdry(facets,k,N=None):
    """signed boundary matrix: rows = all (k-1)-subsets of range(N) if N given else those occurring"""
    if N is None:
        ridges=sorted({F[:i]+F[i+1:] for F in facets for i in range(k)})
    else:
        ridges=list(itertools.combinations(range(N),k-1))
    idx={r:i for i,r in enumerate(ridges)}
    B=np.zeros((len(ridges),len(facets)))
    for j,F in enumerate(facets):
        for i in range(k):
            B[idx[F[:i]+F[i+1:]],j]=(-1)**i
    return B
def spec(facets,k):
    if not facets: return np.zeros(0)
    B=bdry(facets,k)
    M=B.T@B
    return np.sort(np.linalg.eigvalsh(M))[::-1]
def S(facets,k,t):
    ev=spec(facets,k)
    return float(ev[:t].sum())
