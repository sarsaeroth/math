"""Search weights w for S(x)=sum x^{w.n} q^{E(n)+b.n}/((q)_{n1}(q)_{n2}(q^2;q^2)_{n3}), b=(0,-1,2),
whose bivariate plethystic log is sparse/bounded (product-like in x and q)."""
import numpy as np, itertools, sys
Lq=36; Lx=14
b=(0,-1,2)
def E(n): n1,n2,n3=n; return n1*n1+n2*n2+2*n3*n3-n1*n2-2*n2*n3+b[0]*n1+b[1]*n2+b[2]*n3
def ipoch(d,n):
    z=np.zeros(Lq,dtype=object); z[0]=1
    for j in range(1,n+1):
        s=d*j
        for k in range(s,Lq): z[k]+=z[k-s]
    return z
cache={}
terms=[]
R=16
for n in itertools.product(range(R),repeat=3):
    e=E(n)
    if e<0 or e>=Lq: 
        if e<0: print('neg',n); 
        continue
    t=np.zeros(Lq,dtype=object); t[e]=1
    for d,m in zip((1,1,2),n):
        if m:
            if (d,m) not in cache: cache[(d,m)]=ipoch(d,m)
            t=np.convolve(t,cache[(d,m)])[:Lq]
    terms.append((n,t))
def biv(w):
    S=np.zeros((Lx,Lq),dtype=object)
    for n,t in terms:
        k=sum(a*c for a,c in zip(w,n))
        if k<Lx: S[k]+=t
    return S
def plog(S):
    # S = prod_{(i,j)!=(0,0)} (1-x^i q^j)^{-a_ij}; compute a via log-derivative-free recursive division
    S=S.copy(); a={}
    order=sorted([(i,j) for i in range(Lx) for j in range(Lq) if (i,j)!=(0,0)],key=lambda p:(p[0]+p[1],p[0]))
    # use grading by total degree i+j (x and q both positive-ish); need S[0,0]=1
    assert S[0,0]==1
    for (i,j) in order:
        c=S[i,j]
        if c==0: continue
        a[(i,j)]=c
        # divide S by (1-x^i q^j)^{-c}, i.e. multiply by (1-x^i q^j)^c
        for _ in range(abs(c)):
            T=S.copy()
            if c>0:
                T[i:,j:]-=S[:Lx-i,:Lq-j]
            else:
                # multiply by 1/(1-m): T = S + m*T recursively
                T=S.copy()
                for ii in range(i,Lx):
                    for jj in range(j,Lq):
                        T[ii,jj]+=T[ii-i,jj-j]
            S=T
    return a
res=[]
for w in itertools.product(range(4),repeat=3):
    if w==(0,0,0): continue
    S=biv(w)
    if S[0,0]!=1: continue
    a=plog(S)
    m=max(abs(v) for v in a.values()); nz=len(a)
    res.append((m,nz,w))
res.sort()
for r in res[:12]: print(r)
