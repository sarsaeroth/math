from common import *
import numpy as np
L=120
def poch(a,step,n,L=L):   # prod_{i=0}^{n-1} (1 - q^{a+step*i}) as series
    z=np.zeros(L,dtype=object); z[0]=1
    for i in range(n):
        e=a+step*i
        if e<L: z=z-np.concatenate([np.zeros(e,dtype=object),z[:L-e]])
    return z
def inv(f):
    g=np.zeros(L,dtype=object); g[0]=1  # f[0]=1
    for n in range(1,L): g[n]=-sum(f[k]*g[n-k] for k in range(1,n+1))
    return g
def mul(a,b): return np.convolve(a,b)[:L]
def shift(f,e): 
    out=np.zeros(L,dtype=object)
    if e<L: out[e:]=f[:L-e]
    return out
IP={}
def ipq(n):  # 1/(q)_n
    if n not in IP: IP[n]=ip(1,n,L)
    return IP[n]
U=np.zeros(L,dtype=object); V=np.zeros(L,dtype=object)
for j in range(12):
    for l in range(14):
        P=poch(1,2,j+l+1)
        e=2*j*j+2*j+l*l
        if e<L: U+=shift(mul(mul(P,ipq(2*l)),ipq(2*j+1)),e)
        e=2*j*j+l*l+l
        if e<L: V+=shift(mul(mul(P,ipq(2*l+1)),ipq(2*j)),e)
phi=np.zeros(L,dtype=object); Psi=np.zeros(L,dtype=object)
for m in range(-12,13):
    if m*m<L: phi[m*m]+=1
    if m*m+m<L: Psi[m*m+m]+=1
lhs=mul(phi,U)+mul(Psi,V)
# target: (q)_inf * 3 (q3)^2 (q6) / ((q)^2 (q2)) = 3 (q3)^2(q6)/((q)(q2))
qinf=lambda k: poch(k,k,L//k+1)
T=3*mul(mul(mul(qinf(3),qinf(3)),qinf(6)),inv(mul(qinf(1),qinf(2))))
print('phi U + Psi V == (q)_inf * product :', all(lhs[:110]==T[:110]))
import pickle; pickle.dump((U,V),open('uv.pkl','wb'))
for name,f in (('U',U),('V',V)):
    c0,a=plog(f[:70]); print(name,f[:12],'\n plog',[str(x) for x in a[1:37]])
