# Abebe's conjecture (k=3, 2-dim complexes): sum_{i<=t} lam_i(d2 d2^T) <= 2 f2 + C(t+2,3)
# Duval-Reiner (r=2): sum_{i<=t} lam_i <= sum_{i<=t} #{v: deg2(v) >= i}
import numpy as np, itertools, sys
from math import comb
def setup(n):
    E=list(itertools.combinations(range(n),2)); ei={e:i for i,e in enumerate(E)}
    T=list(itertools.combinations(range(n),3))
    B=np.zeros((len(T),len(E)))  # rows: boundary vectors of triangles
    for j,(a,b,c) in enumerate(T):
        B[j,ei[(b,c)]]=1; B[j,ei[(a,c)]]=-1; B[j,ei[(a,b)]]=1
    return E,T,B
def check_batch(n,B,T,masks):
    # masks: (b, |T|) bool
    out=[]
    Bt=B
    G=np.einsum('bt,te,tf->bef',masks.astype(float),Bt,Bt)   # L = sum_F b_F b_F^T
    lam=np.linalg.eigvalsh(G)[:,::-1]
    f=masks.sum(1)
    cs=np.cumsum(lam,1)
    tt=np.arange(1,lam.shape[1]+1)
    abebe=cs-(2*f[:,None]+np.array([comb(t+2,3) for t in tt])[None,:])
    # Duval-Reiner: vertex degrees
    V=np.zeros((len(T),n))
    for j,tri in enumerate(T): V[j,list(tri)]=1
    deg=masks.astype(float)@V  # (b,n)
    conj=np.stack([(deg>=i).sum(1) for i in tt],1)
    dr=cs-np.cumsum(conj,1)
    return abebe.max(1),dr.max(1),abebe.argmax(1)
if __name__=="__main__":
    n=int(sys.argv[1]); E,T,B=setup(n); m=len(T)
    worstA=-1e9; worstD=-1e9; exA=None
    N=1<<m; chunk=1<<14
    for s in range(0,N,chunk):
        idx=np.arange(s,min(N,s+chunk))
        masks=((idx[:,None]>>np.arange(m)[None,:])&1).astype(bool)
        a,d,am=check_batch(n,B,T,masks)
        i=a.argmax()
        if a[i]>worstA: worstA=a[i]; exA=(idx[i],am[i]+1)
        worstD=max(worstD,d.max())
    print('n',n,'complexes',N,'max Abebe excess',worstA,'at',exA,'max Duval-Reiner excess',worstD)
