# Claim tested (Lew's conjecture, k=3): S_t - f <= C(t,2) + 2t for all 2-complexes on n vertices, all t.
# Also records max of S_t - f per t.
import numpy as np, sys
from simp import setup
n=int(sys.argv[1]); E,T,B=setup(n); m=len(T); N=1<<m; chunk=1<<13
best=np.full(len(E),-1e9)
for s in range(0,N,chunk):
    idx=np.arange(s,min(N,s+chunk))
    masks=((idx[:,None]>>np.arange(m)[None,:])&1).astype(float)
    G=np.einsum('bt,te,tf->bef',masks,B,B)
    lam=np.linalg.eigvalsh(G)[:,::-1]
    val=np.cumsum(lam,1)-masks.sum(1)[:,None]
    best=np.maximum(best,val.max(0))
t=np.arange(1,len(E)+1); rhs=t*(t-1)/2+2*t
print('n',n,'max S_t - f by t:',[round(x,4) for x in best])
print('Lew RHS            :',list(rhs.astype(int)))
print('max violation:',(best-rhs).max())
