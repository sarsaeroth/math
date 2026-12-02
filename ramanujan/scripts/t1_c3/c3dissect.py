import numpy as np, sys
sys.path.insert(0,'.')
from common import plog
exec(open('b0.py').read().split('for b in [')[0])
for b in [(0,2),(0,1),(1,0),(0,0)]:
    U,V=UV(*b)
    for s in range(-3,4):
        Lp=2*L-8; W=[0]*(Lp+10)
        for n in range(L):
            if 2*n+5<len(W): W[2*n+5]+=U[n]
            if 0<=2*n+s+5<len(W): W[2*n+s+5]+=V[n]
        nz=[i for i,v in enumerate(W) if v]; lo=nz[0]
        c0,a=plog(W[lo:lo+150])
        ok=all(x.denominator==1 and abs(x)<=3 for x in a[1:])
        if ok: print('b2,b3=',b,'shift s=',s,'PRODUCT-like, exps',[int(x) for x in a[1:40]])
    print('done',b,flush=True)
