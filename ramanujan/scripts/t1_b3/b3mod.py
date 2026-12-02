import numpy as np, sys
sys.path.insert(0,'../t1_c3'); from common import plog
exec(open('b3.py').read().split('def UV(')[0])
def piece(M,rho,N3=30):
    g=np.zeros(L,dtype=object)
    for n3 in range(N3):
        c=n3; base=iq(1,n3)
        for k in range(c+1):
            if k%M!=rho: continue
            l=k//2
            e=n3*n3+2*(k*k-c*k-l*l-(l if k%2 else 0))
            if e+OFF>=L: continue
            g+=shift(mul(base,qbQ(c,k)),e+OFF)
    return g
for M in (3,4,6):
    for rho in range(M):
        g=piece(M,rho); nz=[i for i in range(L) if g[i]]
        if not nz: continue
        lo=nz[0]; c0,a=plog(list(g[lo:lo+130]))
        ok=all(x.denominator==1 and abs(x)<=3 for x in a[1:])
        print(M,rho,'lo',lo-OFF,'c0',c0,'BOUNDED' if ok else '-',[str(x) for x in a[1:16]])
