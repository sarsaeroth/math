import numpy as np, pickle
L=150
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
# double sum U0 = sum q^{2j^2+l^2} (q;q^2)_{j+l}/((q)_{2l}(q)_{2j})
D=np.zeros(L,dtype=object)
for j in range(10):
    for l in range(13):
        e=2*j*j+l*l
        if e<L: D+=shift(mul(poch(1,2,j+l),inv(mul(poch(1,1,2*l),poch(1,1,2*j)))),e)
# Bailey form: (-q;q^2)_inf sum_p Q^{p^2}/(Q)_p sum_k [p,k]_Q Q^{(3k^2-k)/2}/(Q;Q^2)_k   (Q=q^2)
B=np.zeros(L,dtype=object)
for p in range(9):
    for k in range(p+1):
        e=2*p*p+3*k*k-k
        if e<L: B+=shift(inv(mul(mul(poch(2,2,k),poch(2,2,p-k)),poch(2,4,k))),e)
mq=np.zeros(L,dtype=object); mq[0]=1
for n in range(1,L,2): mq=mq+np.concatenate([np.zeros(n,dtype=object),mq[:L-n]])
print('U0 double sum == Bailey form:',all(D==mul(mq,B)))
