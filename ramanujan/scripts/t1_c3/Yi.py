import numpy as np
from common import plog
L=80
def poch(a,step,n):
    z=np.zeros(L,dtype=object); z[0]=1
    for i in range(n):
        e=a+step*i
        if e<L: z=z-np.concatenate([np.zeros(e,dtype=object),z[:L-e]])
    return z
def inv(f):
    g=np.zeros(L,dtype=object); g[0]=1
    for n in range(1,L): g[n]=-sum(f[k]*g[n-k] for k in range(1,n+1))
    return g
def mul(a,b): return np.convolve(a,b)[:L]
def shift(f,e):
    out=np.zeros(L,dtype=object)
    if 0<=e<L: out[e:]=f[:L-e]
    return out
def Y(i):
    out=np.zeros(L,dtype=object)
    for n in range(10):
        e=2*n*n+2*n*i-n
        if e>=L: break
        f=np.zeros(L,dtype=object); f[0]=1
        if n+i<L: f[n+i]-=1
        out+=(-1)**n*shift(mul(f,inv(mul(poch(1,1,n),poch(1,2,n)))),e)
    return out
# check W numerically: W = sum_i q^{i^2-i}/(q)_i * Y(i)
W=np.zeros(L,dtype=object)
Ys=[Y(i) for i in range(10)]
for i in range(10):
    e=i*i-i
    if e<L: W+=shift(mul(Ys[i],inv(poch(1,1,i))),e)
# target (-q;q)/(q^2,q^4;q^6)
t=mul(inv(poch(1,1,L)),poch(2,2,L)) # (-q;q) = (q^2;q^2)/(q;q)
t=mul(t,inv(mul(poch(2,6,L//6+1),poch(4,6,L//6+1))))
print('W == target:',all(W[:70]==t[:70]))
for i in range(4):
    d=Ys[i]; nz=[k for k in range(L) if d[k]]
    if not nz: print('Y',i,'= 0'); continue
    lo=nz[0]; c0,a=plog(list(d[lo:lo+50])); print('Y',i,'lo',lo,'c0',c0,[str(x) for x in a[1:30]])
