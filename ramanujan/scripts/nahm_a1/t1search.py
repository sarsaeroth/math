import itertools, numpy as np
from fractions import Fraction as F
from prod import nahm_AD, prod_exps
import nahm as N
L=90
def ser_prod(S,Nmod,L):
    s=np.zeros(L,dtype=object); s[0]=1
    for r in S:
        e=r
        while e<L:
            for k in range(e,L): s[k]+=s[k-e]
            e+=Nmod
    return s
def periodic(a,maxp=72):
    for p in range(1,maxp+1):
        if len(a)>=p+20 and all(a[i]==a[i+p] for i in range(len(a)-p)): return p
    return None
for X in ['C3','B3']:
    C,D=N.CART[X]; AD=[[F(C[i][j]*D[j]) for j in range(3)] for i in range(3)]
    den,f=nahm_AD(AD,D,[0,0,0],L); f=f[:L]
    hits=0
    for Nmod in (9,18,36):
        pairs=[(r,Nmod-r) for r in range(1,(Nmod+1)//2)] + ([(Nmod//2,)] if Nmod%2==0 else [])
        for mask in itertools.product((0,1,2),repeat=len(pairs)) if Nmod<=18 else []:
            S=[r for m,pr in zip(mask,pairs) for _ in range(m) for r in pr]
            P=ser_prod(S,Nmod,L); R=f-P
            nz=[i for i,v in enumerate(R) if v]
            if not nz: print(X,'single product',Nmod,S); hits+=1; continue
            k=nz[0]; c=R[k]; part=R[k:]
            if any(int(v)%c for v in part): continue
            a=prod_exps([v//c for v in part],L-k)
            p=periodic(a)
            if p and p<=72: print(X,'P=',Nmod,S,'+ %d q^%d * prod period'%(c,k),p,a[:p]); hits+=1
    print(X,'hits',hits)
