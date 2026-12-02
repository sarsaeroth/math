# Claim tested: Lew's conjecture (k=3) S_t <= f + C(t,2) + 2t for every family of f <= 5 triangles on 7 vertices
# (covers every ridge-connected 2-complex with <= 5 triangles, which has <= f+2 vertices), all t.
import numpy as np, itertools, sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from simp import setup
n=7; E,T,B=setup(n); m=len(T)
worst=-1e9
for f in range(1,6):
    combs=np.array(list(itertools.combinations(range(m),f)))
    for s in range(0,len(combs),20000):
        c=combs[s:s+20000]
        Bs=B[c]                      # (b,f,edges)
        M=np.einsum('bie,bje->bij',Bs,Bs)
        lam=np.linalg.eigvalsh(M)[:,::-1]; cs=np.cumsum(lam,1)
        t=np.arange(1,f+1); rhs=f+t*(t-1)/2+2*t
        worst=max(worst,(cs-rhs[None,:]).max())
print('max Lew violation, f<=5, n=7:',worst)
