import numpy as np
from math import pi, sqrt
X=2*10**6
e2=np.ones(X+1); e3=np.ones(X+1); mu=np.arange(X+1,dtype=float)
sp=np.ones(X+1,bool); sp[:2]=False
for p in range(2,X+1):
    if not sp[p]: continue
    sp[p*p::p]=False
    idx=np.arange(p,X+1,p)
    mu[idx]*= (1+1/p)
    if p==2: e3[idx]=0
    elif p%4==3: e2[idx]=0
    else: e2[idx]*=2
    if p%3==2: e3[idx]=0
    elif p%3==1: e3[idx]*=2
e2[4::4]=0; e3[9::9]=0
n=np.arange(1,X+1)
print("mean e2",e2[1:].mean()," pred 3/(2pi)=",3/(2*pi))
print("mean e3",e3[1:].mean()," pred 2sqrt3/(3pi)=",2*sqrt(3)/(3*pi))
print("mean mu/N",(mu[1:]/n).mean()," pred 15/pi^2=",15/pi**2)
print("frac N with e2>0:",(e2[1:]>0).mean()," e3>0:",(e3[1:]>0).mean(), " both:",((e2[1:]>0)&(e3[1:]>0)).mean())
