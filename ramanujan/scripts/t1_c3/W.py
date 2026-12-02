import numpy as np
L=90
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
W=np.zeros(L,dtype=object)
for k in range(12):
    for i in range(14):
        p=k+i
        if p==0: continue
        e=p*p-p+(3*k*k-k)//2
        if e>=L: continue
        # x^{p^2-p}/(x)_{p-1} * [p,k] x^{(3k^2-k)/2}/(x;x^2)_k = x^e (1-x^p)/((x)_k (x)_i (x;x^2)_k)
        f=np.zeros(L,dtype=object); f[0]=1
        if p<L: f[p]-=1
        W+=shift(mul(f,inv(mul(mul(poch(1,1,k),poch(1,1,i)),poch(1,2,k)))),e)
T=mul(poch(6,6,L//6+1),inv(poch(1,1,L)))
print('W == (x^6;x^6)/(x;x):',all(W[:85]==T[:85]))
