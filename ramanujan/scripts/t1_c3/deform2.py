import numpy as np, itertools
Lq=40; Lx=16; P=2147483629
b=(0,-1,2)
def E(n): n1,n2,n3=n; return n1*n1+n2*n2+2*n3*n3-n1*n2-2*n2*n3+b[0]*n1+b[1]*n2+b[2]*n3
def ipoch(d,n):
    z=np.zeros(Lq,dtype=np.int64); z[0]=1
    for j in range(1,n+1):
        s=d*j
        for k in range(s,Lq): z[k]=(z[k]+z[k-s])%P
    return z
cache={}; terms=[]
for n in itertools.product(range(24),repeat=3):
    e=E(n)
    if e<0 or e>=Lq: continue
    t=np.zeros(Lq,dtype=np.int64); t[e]=1
    for d,m in zip((1,1,2),n):
        if m:
            if (d,m) not in cache: cache[(d,m)]=ipoch(d,m)
            t=np.array([int(v)%P for v in np.convolve(t.astype(object),cache[(d,m)].astype(object))[:Lq]],dtype=np.int64)
    terms.append((n,t))
def sym(c): c%=P; return c if c<P//2 else c-P
def mulbinom(S,i,j,c):
    # multiply S by (1 - x^i q^j)^c mod P
    out=S.copy(); coef=1; k=1
    while i*k<Lx and j*k<Lq:
        # coefficient of m^k in (1-m)^c : (-1)^k C(c,k) generalized
        coef=coef*((c-k+1)%P)%P*pow(k,P-2,P)%P
        cf=coef if k%2==0 else (-coef)%P
        out[i*k:,j*k:]=(out[i*k:,j*k:]+cf*S[:Lx-i*k,:Lq-j*k])%P
        k+=1
    return out
def plog(S):
    S=S.copy(); a={}
    for tot in range(1,Lx+Lq):
        for i in range(0,min(tot,Lx-1)+1):
            j=tot-i
            if j>=Lq: continue
            c=sym(S[i,j])
            if c: a[(i,j)]=c; S=mulbinom(S,i,j,c)
    return a
res=[]
for w in itertools.product(range(4),repeat=3):
    if w==(0,0,0): continue
    S=np.zeros((Lx,Lq),dtype=np.int64)
    for n,t in terms:
        k=sum(x*y for x,y in zip(w,n))
        if k<Lx: S[k]=(S[k]+t)%P
    if S[0,0]!=1: continue   # need constant term 1 (x^0 q^0)
    a=plog(S); m=max(abs(v) for v in a.values())
    res.append((m,len(a),w))
res.sort(); [print(r) for r in res[:10]]
