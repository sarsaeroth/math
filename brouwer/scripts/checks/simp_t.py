# exhaustive per-t maximum of S_t - 2 f over all 2-complexes on n vertices
import numpy as np, sys
from simp import setup
n=int(sys.argv[1]); E,T,B=setup(n); m=len(T); N=1<<m; chunk=1<<13
best=np.full(len(E),-1e9)
for s in range(0,N,chunk):
    idx=np.arange(s,min(N,s+chunk))
    masks=((idx[:,None]>>np.arange(m)[None,:])&1).astype(float)
    G=np.einsum('bt,te,tf->bef',masks,B,B)
    lam=np.linalg.eigvalsh(G)[:,::-1]
    val=np.cumsum(lam,1)-2*masks.sum(1)[:,None]
    best=np.maximum(best,val.max(0))
print('n',n,'max_X S_t-2f by t:',[round(x,6) for x in best])
