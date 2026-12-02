import numpy as np, itertools
from fractions import Fraction as Fr
L=90
def ip(d,n,L=L):
    z=np.zeros(L,dtype=object); z[0]=1
    for j in range(1,n+1):
        for k in range(d*j,L): z[k]+=z[k-d*j]
    return z
_C={}
def ipc(d,n):
    if (d,n) not in _C: _C[(d,n)]=ip(d,n)
    return _C[(d,n)]
def plog(f):
    f=[Fr(x) for x in f]; c0=f[0]; f=[x/c0 for x in f]; N=len(f); g=[Fr(0)]*N
    for n in range(1,N): g[n]=n*f[n]-sum(g[k]*f[n-k] for k in range(1,n))
    a=[Fr(0)]*N
    for n in range(1,N): a[n]=(g[n]-sum(d*a[d] for d in range(1,n) if n%d==0))/n
    return c0,a
def W(m,R=30):
    out=np.zeros(L,dtype=object)
    for n1,n2 in itertools.product(range(R),repeat=2):
        e=n1*n1-n1*n2+n2*n2-n2*(1+2*m)
        if e>=L: continue
        assert e>=-m*m-2*m-5
        sh=e
        t=np.convolve(ipc(1,n1),ipc(1,n2))[:L]
        if sh>=0: out[sh:]+=t[:L-sh]
        else: out+=np.concatenate([t[-sh:],np.zeros(-sh,dtype=object)])
    return out
