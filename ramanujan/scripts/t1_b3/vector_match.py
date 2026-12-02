import numpy as np, itertools, pickle
Lq=50; Lp=2*Lq+4
def ip(d,n,L):
    z=np.zeros(L,dtype=np.int64); z[0]=1
    for j in range(1,n+1):
        for k in range(d*j,L): z[k]+=z[k-d*j]
    return z
I2=[ip(2,n,Lq) for n in range(20)]; I1=[ip(1,n,Lq) for n in range(30)]
pair={}
for n1 in range(9):
    for n2 in range(16):
        pair[(n1,n2)]=np.convolve(I2[n1],I2[n2])[:Lq]
trip={}
def f(b):
    out=np.zeros(Lq,dtype=np.int64)
    for n1 in range(9):
        for n2 in range(16):
            for n3 in range(26):
                e=2*n1*n1+2*n2*n2+n3*n3-2*n1*n2-2*n2*n3+b[0]*n1+b[1]*n2+b[2]*n3
                if e<0: return None
                if e>=Lq: continue
                key=(n1,n2,n3)
                t=np.convolve(pair[(n1,n2)],I1[n3])[:Lq]
                out[e:]+=t[:Lq-e]
    return out
def prodp(fs,L):
    z=np.zeros(L,dtype=object); z[0]=1
    for e,s,pw in fs:
        for _ in range(abs(pw)):
            if e>=L: continue
            if pw>0: z=z+s*np.concatenate([np.zeros(e,dtype=object),z[:L-e]])
            else:
                for k in range(e,L): z[k]-=s*z[k-e]
    return z
pieces={}
for r in (1,2,3,4):
    g=prodp([(e,1,3) for e in range(1,Lp,2)]+[(e,-1,1) for e in range(1,Lp) if e%9 in (r,9-r,0)]+[(e,-1,-1) for e in range(4,Lp,4)],Lp)
    pieces[(r,'even')]=[int(g[2*n]) for n in range(Lq)]
    pieces[(r,'odd')]=[int(g[2*n+1]) for n in range(Lq)]
res={}
for b in itertools.product(range(-2,4),repeat=3):
    fb=f(b)
    if fb is None: continue
    fl=[int(v) for v in fb]
    nz=[i for i,v in enumerate(fl) if v]
    if not nz: continue
    lo=nz[0]; norm=fl[lo:lo+40]
    for key,pc in pieces.items():
        pz=[i for i,v in enumerate(pc) if v]; plo=pz[0]
        pn=pc[plo:plo+40]
        # allow overall constant multiple
        m=min(len(norm),len(pn))
        if m>=25 and pn[0]!=0 and all(norm[i]*pn[0]==pn[i]*norm[0] for i in range(m)):
            res.setdefault(key,[]).append((b,lo,plo,norm[0]//pn[0] if norm[0]%pn[0]==0 else (norm[0],pn[0])))
for key in sorted(pieces):
    print(key, res.get(key,'no match'))
