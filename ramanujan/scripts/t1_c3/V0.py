import numpy as np, pickle, sympy as sp
L=120
def poch(a,step,n):
    z=np.zeros(L,dtype=object); z[0]=1
    for i in range(n):
        e=a+step*i
        if e<L: z=z-np.concatenate([np.zeros(e,dtype=object),z[:L-e]])
    return z
def ppos(a,step,n):
    z=np.zeros(L,dtype=object); z[0]=1
    for i in range(n):
        e=a+step*i
        if e<L: z=z+np.concatenate([np.zeros(e,dtype=object),z[:L-e]])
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
res=pickle.load(open('b0long.pkl','rb')); V0=res[(0,0)][1]
# V0 = q (-Q;Q)_inf sum_{p,k} q^{2p^2+2p+3k^2+2k-2k^2-2k...}: use derived form
tot=np.zeros(L,dtype=object)
for p in range(9):
    for k in range(p+1):
        e=2*p*p+2*p+3*k*k+2*k   # Q^{p^2+p} * q^{3k^2+2k}
        e+=0
        if e>=L: continue
        den=mul(mul(mul(poch(2,2,k),poch(2,2,p-k)),poch(1,2,k+1)),ppos(2,2,k))
        tot+=shift(inv(den),e)
# careful: Q^{p^2+p} q^{3k^2+2k} -- above e already = 2p^2+2p+3k^2+2k
lhs=shift(mul(ppos(2,2,L),tot),1)
print('V0 Bailey form check:',all(lhs[:110]==V0[:110]))
q=sp.symbols('q'); Q=q**2
def P(y,base,n): return sp.prod([1-y*base**i for i in range(n)]) if n>0 else sp.Integer(1)
def bh(k): return q**(k*k)/(P(q,Q,k+1)*P(Q**2,Q**2,k))
a=Q
def alpha(n):
    s=sum(P(a,Q,n+j)*(-1)**(n-j)*Q**((n-j)*(n-j-1)//2)*bh(j)/P(Q,Q,n-j) for j in range(n+1))
    return sp.factor(sp.cancel((1-a*Q**(2*n))/(1-a)*s))
for n in range(6): print('alpha#',n,alpha(n))
