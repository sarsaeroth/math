import numpy as np, sys
sys.path.insert(0,'.')
from common import plog
exec(open('b0.py').read().split('for b in [')[0])
for b in [(0,2),(0,0),(-1,2),(0,1),(1,0),(1,2),(-2,2)]:
    try: U,V=UV(*b)
    except AssertionError: print('skip',b); continue
    W=[0]*(4*L+8)
    for n in range(L):
        W[4*n+1]+=U[n]; W[4*n]+=V[n]   # r*W(r) = r U(r^4) + V(r^4)
    nz=[i for i,v in enumerate(W) if v]; lo=nz[0]
    c0,a=plog(W[lo:lo+300])
    bad=[i for i in range(1,len(a)) if not (a[i].denominator==1 and abs(a[i])<=3)]
    print('b2,b3=',b,'lo',lo,'c0',c0,'first bad index',bad[:3],'exps',[str(x) for x in a[1:30]],flush=True)
