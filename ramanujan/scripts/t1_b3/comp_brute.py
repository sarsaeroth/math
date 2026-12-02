import numpy as np
Lq=110; Lp=2*Lq
def prodp(fs,L):
    z=np.zeros(L,dtype=object); z[0]=1
    for e,s,pw in fs:
        for _ in range(abs(pw)):
            if e>=L: continue
            if pw>0: z=z+s*np.concatenate([np.zeros(e,dtype=object),z[:L-e]])
            else:
                for k in range(e,L): z[k]-=s*z[k-e]
    return z
def ip(d,n,L):
    z=np.zeros(L,dtype=object); z[0]=1
    for j in range(1,n+1):
        for k in range(d*j,L): z[k]+=z[k-d*j]
    return z
def f(b):
    out=np.zeros(Lq,dtype=object)
    for n1 in range(12):
        for n2 in range(23):
            for n3 in range(34):
                e=2*n1*n1+2*n2*n2+n3*n3-2*n1*n2-2*n2*n3+b[0]*n1+b[1]*n2+b[2]*n3
                if e<0 or e>=Lq: continue
                t=np.convolve(np.convolve(ip(2,n1,Lq),ip(2,n2,Lq))[:Lq],ip(1,n3,Lq))[:Lq]
                out[e:]+=t[:Lq-e]
    return out
def side(r):  # (-p;p^2)^3 (p^r,p^{9-r},p^9;p^9)/(p^4;p^4)
    fs=[(e,1,3) for e in range(1,Lp,2)]+[(e,-1,1) for e in range(1,Lp) if e%9 in (r,9-r,0)]+[(e,-1,-1) for e in range(4,Lp,4)]
    return prodp(fs,Lp)
F1=side(1); F2=side(2); F4=side(4)
print('control B=0:', list(f((0,0,0)))==[F4[2*n] for n in range(Lq)])
print('f(0,0,1) == even part of side(1):', list(f((0,0,1)))==[F1[2*n] for n in range(Lq)])
print('f(2,-2,1) == p^-1 odd part of side(2):', list(f((2,-2,1)))==[F2[2*n+1] for n in range(Lq)])
