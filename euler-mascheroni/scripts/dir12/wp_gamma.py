# Claim tested: W_p = sum (-1)^k k! lies in Q + Q*Gamma_p'(0) with small coefficients (a p-adic "bridge").
# Gamma_p'(0) computed two ways: (A) BPS (2.12): sum_{k>0} p^{k-1} B_{kp} (k-1)!,  D(z)=exp(z+z^p/p)=sum B_k z^k
#                                 (B) Morita: (Gamma_p(p^M)-1)/p^M  mod p^M   (independent cross-check)
# Then 3-term p-adic lattice reduction for a + b W_p + c G = 0 mod p^N.
from fractions import Fraction as F
from math import factorial as fact
from sympy.polys.matrices import DomainMatrix
from sympy import ZZ
import math
def vp(n,p):
    v=0
    while n%p==0: n//=p; v+=1
    return v
def modp(fr,mod):  # Fraction with p-unit denominator -> integer mod `mod`
    return fr.numerator*pow(fr.denominator,-1,mod)%mod
def vfr(x,p):
    if x==0: return 10**9
    return vp(abs(x.numerator),p)-vp(x.denominator,p)
def gamma_prime_shapiro(p,N):
    mod=p**N
    K=int((N+8)*p/(p-1))+8
    top=K*p+1
    B=[F(0)]*(top+1); B[0]=F(1)
    for k in range(top):
        B[k+1]=(B[k]+(B[k-p+1] if k-p+1>=0 else 0))/(k+1)
    terms=[F(p**(k-1)*fact(k-1))*B[k*p] for k in range(1,K+1)]
    tail=[vfr(t,p) for t in terms[-6:]]
    assert min(tail)>=N+2, ("tail too big",tail)
    s=sum(terms,F(0)); v=vfr(s,p); assert v>=0, v
    num,den=s.numerator,s.denominator; e=vp(den,p); den//=p**e; num//=p**e
    return num*pow(den,-1,mod)%mod
def gamma_prime_morita(p,M):
    mod=p**(2*M); prod=1
    for j in range(1,p**M):
        if j%p: prod=prod*j%mod
    g=(-1)**(p**M)*prod%mod
    return ((g-1)//p**M) % p**M if (g-1)%p**M==0 else None
def lll_exact(b,delta=F(3,4)):
    b=[list(map(int,r)) for r in b]; n=len(b)
    def dot(u,v): return sum(x*y for x,y in zip(u,v))
    def gs():
        bs=[]; mu=[[F(0)]*n for _ in range(n)]
        for i in range(n):
            v=[F(x) for x in b[i]]
            for j in range(i):
                mu[i][j]=F(dot(b[i],[0]*0 or b[j]) if False else sum(F(x)*y for x,y in zip(b[i],bs[j])))/sum(y*y for y in bs[j])
                v=[a-mu[i][j]*c for a,c in zip(v,bs[j])]
            bs.append(v)
        return bs,mu
    k=1
    while k<n:
        bs,mu=gs()
        for j in range(k-1,-1,-1):
            q=round(mu[k][j])
            if q: b[k]=[a-q*c for a,c in zip(b[k],b[j])]; bs,mu=gs()
        nk=sum(x*x for x in bs[k]); nk1=sum(x*x for x in bs[k-1])
        if nk >= (delta-mu[k][k-1]**2)*nk1: k+=1
        else: b[k],b[k-1]=b[k-1],b[k]; k=max(k-1,1)
    return b
def W(p,N):
    mod=p**N; K=1
    while sum(vp(i,p) for i in range(1,K+1))<N: K+=1
    return sum((-1)**k*fact(k) for k in range(K+1))%mod
for p,M in []:
    a=gamma_prime_shapiro(p,M); b=gamma_prime_morita(p,M)
    print(f"cross-check p={p} mod p^{M}: Shapiro {a}  Morita {b}  agree={a==b}  (also -Morita: {(-b)%p**M==a})")
for p,N in [(3,300),(5,200),(7,170),(11,140)]:
    G=gamma_prime_shapiro(p,N); w=W(p,N); mod=p**N
    rows=lll_exact([[mod,0,0],[-w%mod,1,0],[-G%mod,0,1]])
    best=min(rows,key=lambda r:max(abs(int(x)) for x in r))
    h=math.log10(max(abs(int(x)) for x in best))
    print(f"p={p:2d} N={N}: log10 p^N={N*math.log10(p):.0f}, generic shortest ~ p^(N/3) -> {N*math.log10(p)/3:.1f} digits; found relation height {h:.1f} digits  vec={[int(x) for x in best][:3] if h<10 else '...'}")
