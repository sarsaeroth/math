import numpy as np
from analyze import lhs_target
for x,th,tag in [(2.5,0.3,'2.5_0.3'),(3.0,0.2,'3_0.2')]:
    S=np.concatenate([np.load('S_%s_%d_%d.npy'%(tag,b*1000+1,(b+1)*1000+1)) for b in range(6)])
    P=np.sqrt(x)/2*np.cumsum(S); T=lhs_target(x,th); m=np.arange(1,len(S)+1.0)
    for K in (4,8,12):
        us=sorted([n+th for n in range(K)]+[n+1-th for n in range(K)])
        cols=[np.ones_like(m)]
        for u in us:
            w=4*np.pi*np.sqrt(u*x)
            for p in (0.25,0.75):
                cols+= [m**-p*np.cos(w*np.sqrt(m)), m**-p*np.sin(w*np.sqrt(m))]
        A=np.array(cols).T
        sel=m>=500
        coef,res,*_=np.linalg.lstsq(A[sel],P[sel],rcond=None)
        resid=P[sel]-A[sel]@coef
        print('x=%g th=%g K=%2d  L=%.10f  target=%.10f  diff=%.1e  resid rms=%.1e'%(x,th,K,coef[0],T,coef[0]-T,np.sqrt(np.mean(resid**2))))
