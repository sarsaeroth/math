# Claim tested: in Aptekarev-Rivoal forms I_n = c1 + ce e^{-1} + cE Ein(1)
#   = c1 + cE*gamma + e^{-1}(ce + cE*delta),
# the delta-part (q,p) = (d_n cE, -d_n ce) is p-adically compatible with W_p to growing depth,
# i.e. log gcd(d_n ce + d_n cE * W_p, big factorial) grows like a positive multiple of log n!.
# Null hypothesis: random-like (log gcd = O(1) after removing gcd(d_n ce, d_n cE)).
import sys; sys.path.insert(0,'../lean_checks')
from fractions import Fraction as F
from math import comb, factorial as fact, lcm, gcd, log
def dn(n):
    r=1
    for i in range(1,n+1): r=lcm(r,i)
    return r
def ST(N):
    sig,tau,mu,nu={1:1},{1:1},{1:0},{1:0}
    for a in range(1,N):
        sig[a+1]=a*sig[a]; tau[a+1]=a*tau[a]+1; mu[a+1]=a*mu[a]-sig[a]; nu[a+1]=a*nu[a]+tau[a]
    return sig,tau,mu,nu
def form(n):
    sig,tau,mu,nu=ST(n+3)
    p=[(-1)**j*comb(n,j)*comb(n+j,j) for j in range(n+1)]
    q=[(-1)**k*comb(n,k)*comb(2*n+k,n) for k in range(n+1)]
    C=A=B=F(0)
    for j in range(n+1):
        for k in range(n+1):
            c=q[k]*p[j]
            if j==k:
                a=k+1; C+=c*mu[a]; A+=c*nu[a]; B+=c*fact(a-1)
            else:
                s=F(c,j-k); C+=s*(sig[k+1]-sig[j+1]); A+=s*(-tau[k+1]+tau[j+1])
    return C,A,B
M=600; W=sum((-1)**k*fact(k) for k in range(M))   # agrees with every W_p mod p^{v_p(M!)}
for n in (5,10,15,20,25,30,40):
    C,A,B=form(n); d=dn(n)
    a,b=int(d*A),int(d*B); g0=gcd(a,b)
    X=a+b*W; mod=fact(4*n)**2
    g=gcd(X,mod)//gcd(g0,mod)
    print(f"n={n:2d} log gcd(dce+dcE*W,(4n)!^2)/log n! = {log(gcd(X,mod))/log(fact(n)):.3f}   after removing common factor of (ce,cE): {log(max(g,1))/log(fact(n)):.3f}   log gcd(ce,cE)/log n! = {log(g0)/log(fact(n)):.3f}")
