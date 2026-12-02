# (i) companions of (B3,T1) vs direct triple sums;  (ii) independent check of the (C3,T1) theorems of G3, G4
from base import *
from wtest import prodser
def invp(base,n,L):
    s=[0]*L; s[0]=1
    for i in range(1,n+1):
        for t in range(base*i,L): s[t]+=s[t-base*i]
    return s
def nahm(G2,dd,b,L,off=0):
    """sum q^{(1/2) n G2 n + b.n}/prod (q^d;q^d)_n, returned with exponent offset off"""
    out=[0]*(L+off); R=int((2*(L+off))**0.5)*2+8
    I=[[invp(d,n,L+off) for n in range(R)] for d in dd]
    for n1 in range(R):
        for n2 in range(R):
            for n3 in range(R):
                n=(n1,n2,n3)
                e2=sum(G2[i][j]*n[i]*n[j] for i in range(3) for j in range(3))
                e=e2//2+sum(b[i]*n[i] for i in range(3))+off
                if e>=L+off: continue
                assert e>=0
                t=mul(mul(I[0][n1],I[1][n2],L+off-e),I[2][n3],L+off-e)
                for i,c in enumerate(t): out[e+i]+=c
    return out
GB=[[4,-2,0],[-2,4,-2],[0,-2,2]]; GC=[[2,-1,0],[-1,2,-2],[0,-2,4]]
Lq=60; LL=2*Lq+4
def Fa(a):
    F=prodser({1:-1,2:1,3:-1,0:0},4,LL); F=mul(mul(F,F,LL),F,LL)
    F=mul(F,prodser({a:1,9-a:1,0:1},9,LL),LL)
    return mul(F,eta(4,-1,LL),LL)
f=nahm(GB,[2,2,1],[0,0,0],Lq); F=Fa(4)
print('B3 b=(0,0,0): f(p^2)=even part of (-p;p^2)^3 Theta_4/(p^4;p^4), q^<%d:'%Lq,[F[2*n] for n in range(Lq)]==f)
f=nahm(GB,[2,2,1],[0,0,1],Lq); F=Fa(1)
print('B3 b=(0,0,1): f(p^2)=even part of (-p;p^2)^3 Theta_1/(p^4;p^4):',[F[2*n] for n in range(Lq)]==f)
f=nahm(GB,[2,2,1],[2,-2,1],Lq,off=2); F=Fa(2)
print('B3 b=(2,-2,1): f(p^2)=p^-1 * odd part of (-p;p^2)^3 Theta_2/(p^4;p^4):',[0,0]+[F[2*n+1] for n in range(Lq)]==f, f[:8])
# (ii) C3
L=70
S=nahm(GC,[1,1,2],[0,-1,2],L,off=3)
R=etaq({3:2,6:1,1:-2,2:-1},L)
print('G3 theorem (C3,T1) b=(0,-1,2) == 3 eta-product, q^<%d:'%L, S[3:3+L]==[3*c for c in R] and S[:3]==[0,0,0])
f0=nahm(GC,[1,1,2],[0,0,0],L)
phi=[0]*L; psi=[0]*L; T=[0]*L
for m in range(-30,31):
    if m*m<L: phi[m*m]+=1
    if m*m+m<L: psi[m*m+m]+=1
    e=(9*m*m+7*m)//2
    if 0<=e<L: T[e]+=(-1)**(m*(m+1)//2)
mq_odd=prodser({1:-1,2:1,3:-1,0:0},4,L)      # (-q;q^2)
mq_even=etaq({4:1,2:-1},L)                   # (-q^2;q^2)
A=mul(mul(phi,mq_odd,L),mul(prodser({16:1,20:1,0:1},36,L),eta(2,-1,L),L),L)
B=mul(mul(psi,mq_even,L),mul(T,eta(2,-1,L),L),L); B=[0]+B[:-1]
lhs=mul(eta(1,1,L),f0,L)
print('G4 theorem (C3,T1) b=0, q^<%d:'%L, lhs==[a+b for a,b in zip(A,B)])
