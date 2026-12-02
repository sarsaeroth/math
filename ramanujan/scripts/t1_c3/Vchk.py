import numpy as np, pickle
L=90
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
    g=np.zeros(L,dtype=object); g[0]=f[0]
    for n in range(1,L): g[n]=-sum(f[k]*g[n-k] for k in range(1,n+1))
    return g
def mul(a,b): return np.convolve(a,b)[:L]
def shift(f,e):
    out=np.zeros(L,dtype=object)
    if 0<=e<L: out[e:]=f[:L-e]
    return out
U,V=pickle.load(open('uv.pkl','rb'))
# V = (-Q;Q)_inf sum_{k,a} q^{3k^2+4ka+2a^2-k} (1+Q^{a+k}-Q^k)/((Q)_k (q;Q)_k (Q)_a (-Q;Q)_{a+k})
tot=np.zeros(L,dtype=object)
for k in range(10):
    for a in range(10):
        e=3*k*k+4*k*a+2*a*a-k
        if e>=L: continue
        f=np.zeros(L,dtype=object); f[0]=1
        if 2*(a+k)<L: f[2*(a+k)]+=1
        if 2*k<L: f[2*k]-=1
        den=mul(mul(mul(poch(2,2,k),poch(1,2,k)),poch(2,2,a)),ppos(2,2,a+k))
        tot+=shift(mul(f,inv(den)),e)
print('V reduction check:',all(mul(ppos(2,2,L),tot)[:85]==V[:85]))
