import numpy as np, pickle
from fractions import Fraction
L=60; KX=14
P=2147483629
A=pickle.load(open('A.pkl','rb'))  # a_k mod P as series (true integers small? use symmetric lift)
def lift(v): v=int(v)%P; return v if v<P//2 else v-P
F=[[lift(A[k][s]) for s in range(L)] for k in range(KX)]
# multiply by (xq;q)_inf = sum_j (-1)^j q^{j(j+1)/2} x^j/(q)_j
def pinv(n):
    z=[0]*L; z[0]=1
    for j in range(1,n+1):
        for k in range(j,L): z[k]+=z[k-j]
    return z
G=[[0]*L for _ in range(KX)]
for j in range(KX):
    c=pinv(j); e=j*(j+1)//2
    for k in range(KX-j):
        for s in range(L):
            if F[k][s]==0: continue
            for t in range(L-s-e):
                if c[t]: G[j+k][s+t+e]+=(-1)**j*F[k][s]*c[t]
for k in range(KX):
    print(k,[(s,G[k][s]) for s in range(L) if G[k][s]][:12])
