import numpy as np, itertools
L=80
def ip(d,n):
    z=np.zeros(L,dtype=object); z[0]=1
    for j in range(1,n+1):
        for k in range(d*j,L): z[k]+=z[k-d*j]
    return z
C={}
def ipc(d,n):
    if (d,n) not in C: C[(d,n)]=ip(d,n)
    return C[(d,n)]
def plog1(f):
    from fractions import Fraction as Fr
    f=[Fr(x) for x in f]; c0=f[0]; f=[x/c0 for x in f]; N=len(f)
    # g = q f'/f
    g=[Fr(0)]*N
    for n in range(1,N):
        g[n]=n*f[n]-sum(g[k]*f[n-k] for k in range(1,n))
    a=[Fr(0)]*N
    for n in range(1,N):
        a[n]=(g[n]-sum(d*a[d] for d in range(1,n) if n%d==0))/n
    return a
def ser(fixed_idx,val,b=(0,-1,2)):
    out=np.zeros(L,dtype=object)
    for m in itertools.product(range(26),repeat=2):
        n=list(m); n.insert(fixed_idx,val); n1,n2,n3=n
        e=n1*n1+n2*n2+2*n3*n3-n1*n2-2*n2*n3+b[0]*n1+b[1]*n2+b[2]*n3
        if e<0 or e>=L: continue
        t=np.zeros(L,dtype=object); t[e]=1
        for i,(d,k) in enumerate(zip((1,1,2),n)):
            if k and i!=fixed_idx: t=np.convolve(t,ipc(d,k))[:L]
        out+=t
    return out
for idx in range(3):
    for v in range(3):
        s=ser(idx,v); nz=[i for i in range(L) if s[i]]; lead=nz[0]
        a=plog1(s[lead:].tolist())
        print('fix n%d=%d lead q^%d coef %d'%(idx+1,v,lead,s[lead]), 'exps:', [str(x) for x in a[1:31]])
