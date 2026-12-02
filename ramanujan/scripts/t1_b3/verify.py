# Numerical/symbolic verification of every step of the (B3,T1) proof.  x = p^2, q = p^2.
import itertools, sys
from base import *
from wtest import prodser
L=160   # in p
def pser(pairs,L=L):
    s=[0]*L
    for e,c in pairs:
        if 0<=e<L: s[e]+=c
    return s
def invpoch_step(s,n,L):   # multiply series by 1/(1-p^n)
    for i in range(n,L): s[i]+=s[i-n]
def poch_step(s,n,sign,L): # multiply by (1 - sign p^n)
    for i in range(L-1,n-1,-1): s[i]-=sign*s[i-n]
# ---- D0: direct triple sum f_0(q) to q^80 (own code) vs pickled
def f0_direct(Lq=80):
    out=[0]*Lq
    R=int((2*Lq)**0.5)+3
    def inv(base,n):
        s=[0]*Lq; s[0]=1
        for i in range(1,n+1): invpoch_step(s,base*i,Lq)
        return s
    I2=[inv(2,n) for n in range(3*R)]; I1=[inv(1,n) for n in range(3*R)]
    for n1 in range(3*R):
        for n2 in range(3*R):
            e12=n1*n1+(n2-n1)**2
            if e12>=Lq: continue
            t12=mul(I2[n1],I2[n2],Lq)
            for n3 in range(3*R):
                e=e12+(n3-n2)**2
                if e>=Lq: continue
                t=mul(t12,I1[n3],Lq-e)
                for i,c in enumerate(t): out[e+i]+=c
    return out
fd=f0_direct(); fp=get()
print('D0 direct triple sum == pickled series to q^79:', fd==fp[:80])
# ---- Theorem: f_0(p^2) = even part of F(p), F = (-p;p^2)^3 (p^4,p^5,p^9;p^9)/(p^4;p^4)
LL=600
F=prodser({1:-1,2:1,3:-1,0:0},4,LL)       # (-p;p^2) = (p^2;p^4)/(p;p^2)
F=mul(mul(F,F,LL),F,LL)
F=mul(F,prodser({4:1,5:1,0:1},9,LL),LL)
F=mul(F,eta(4,-1,LL),LL)
print('THEOREM f_0(q)=even part of F(p), to q^299:', [F[2*n] for n in range(300)]==fp[:300])
# ---- Step 1 (Durfee): (x^2;x^2) f_0 = even part of phi(p) W(p),
#      W = sum_{k,j} p^{k^2+2j^2} (-x;x)_{k+j}/((x^2;x^2)_k (x^2;x^2)_j)
def Wser(L=L,a=0,b=0):
    W=[0]*L
    K=int(L**0.5)+2
    mq=[[1]+[0]*(L-1)]
    for n in range(1,2*K+2):
        s=mq[-1][:]; poch_step(s,2*n,-1,L); mq.append(s)
    iq=[[1]+[0]*(L-1)]
    for n in range(1,K+2):
        s=iq[-1][:]; invpoch_step(s,4*n,L); iq.append(s)
    for k in range(K+1):
        for j in range(K+1):
            e=k*k+2*j*j+a*k+b*j
            if e>=L or e<0: continue
            t=mul(mul(iq[k],iq[j],L-e),mq[k+j],L-e)
            for i,c in enumerate(t): W[e+i]+=c
    return W
W=Wser()
phi=pser([(n*n,1) for n in range(-20,21)])
lhs=mul(eta(4,1,L),[fp[n//2] if n%2==0 else 0 for n in range(L)],L)
pw=mul(phi,W,L)
print('S1 (p^4;p^4) f_0(p^2) == even part of phi(p)W(p), to p^%d:'%(L-1), all(lhs[n]==pw[n] for n in range(0,L,2)))
# ---- Step 2 (Heine limit): W = (-p;x)_inf sum_j x^{j^2} B_j,
#      B_j = (1/(x^2;x^2)_j) sum_n [j,n]_x x^{n(n+1)/2}/(-p;x)_n
def gauss(n,k,L):
    # [n,k]_x as series in p (x=p^2)
    s=[0]*L; s[0]=1
    for i in range(1,k+1):
        poch_step(s,2*(n-k+i),1,L); invpoch_step(s,2*i,L)
    return s
def inv_mp(n,L):  # 1/(-p;x)_n
    s=[0]*L; s[0]=1
    for i in range(n):
        m=2*i+1
        for t in range(m,L): s[t]-=s[t-m]
    return s
S=[0]*L
for j in range(int((L/2)**0.5)+2):
    e=2*j*j
    if e>=L: break
    Bj=[0]*L
    for n in range(j+1):
        e2=n*(n+1)
        if e2>=L: break
        t=mul(gauss(j,n,L),inv_mp(n,L),L)
        for i in range(L-e2): Bj[e2+i]+=t[i]
    for i in range(1,j+1): invpoch_step(Bj,4*i,L)
    for i in range(L-e): S[e+i]+=Bj[i]
rhs=mul(prodser({1:-1,2:1,3:-1,0:0},4,L),S,L)
print('S2 W == (-p;p^2)_inf sum_j x^{j^2}B_j, to p^%d:'%(L-1), rhs==W)
# ---- Step 5 result: W == (-p;p)(p^4,p^5,p^9;p^9)/(p^4;p^4)
P=mul(mul(eta(2,1,L),eta(1,-1,L),L),mul(prodser({4:1,5:1,0:1},9,L),eta(4,-1,L),L),L)
print('S5 W == (-p;p)(p^4,p^5,p^9;p^9)/(p^4;p^4), to p^%d:'%(L-1), P==W)
