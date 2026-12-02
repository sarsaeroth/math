import numpy as np, sys
sys.path.insert(0,'.')
from common import plog
L=100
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
IQ={}
def iq(n):
    if n not in IQ: IQ[n]=inv(poch(1,1,n))
    return IQ[n]
def qbin(n,k): return mul(mul(poch(1,1,n),iq(k)),iq(n-k))
# general: (q)_inf f_b = sum_{n3} q^{2n3^2+b3 n3}/(Q)_{n3} sum_k q^{k^2-ck}[c,k] theta_k,  c = 2n3 - b2   (b1=0)
def UV(b2,b3,N3=12):
    U=np.zeros(L,dtype=object); V=np.zeros(L,dtype=object)
    for n3 in range(N3):
        c=2*n3-b2
        if c<0: continue
        base=mul(iq(0),inv(poch(2,2,n3)))
        for k in range(c+1):
            if k%2==0:
                l=k//2; e=2*n3*n3+b3*n3+k*k-c*k-l*l      # theta_{2l} = q^{-l^2} phi
            else:
                l=(k-1)//2; e=2*n3*n3+b3*n3+k*k-c*k-l*l-l  # theta_{2l+1} = q^{-l(l+1)} Psi
            assert e>=0, (n3,k,e)
            t=shift(mul(base,qbin(c,k)),e)
            if k%2==0: U+=t
            else: V+=t
    return U,V
for b in [(0,0),(0,2),(-1,2),(1,0),(0,1)]:
    U0,V0=UV(*b)
    for name,f in (('U',U0),('V',V0)):
        nz=[i for i in range(L) if f[i]]; lo=nz[0]
        c0,a=plog(list(f[lo:lo+60])); ints=all(x.denominator==1 for x in a[1:60])
        print('b2,b3=',b,name,'lo',lo,'c0',c0,'integral' if ints else 'non-int',[str(x) for x in a[1:25]])
