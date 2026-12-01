# Note 15 checks. Each block tests one stated claim. Small: runs in well under a minute, < 200 MB.
from mpmath import (mp, mpf, mpc, e1, exp, pi, log, digamma, ci, si, euler, nsum, inf, quad,
                    bernoulli, factorial, binomial, harmonic, sin, cos, linspace)
def moebius(n):
    r=1; p=2
    while p*p<=n:
        if n%p==0:
            n//=p
            if n%p==0: return 0
            r=-r
        p+=1
    return -r if n>1 else r
mp.dps = 30
def delta(z): return exp(z)*e1(z)
def dl(m):    # delta(2 pi i m), m real nonzero (e^z need not be 1)
    return delta(2j*pi*m)

print("C1  sum_{n in Z} delta(2 pi i (k+nq)) = -log(1-zeta) - sum_{b<q} zeta^b/b - 1/(2q),  zeta=e^{-2 pi i k/q}")
for q,k in ((3,1),(5,2),(7,6)):
    lhs = dl(k) + nsum(lambda n: dl(k+n*q)+dl(k-n*q), [1,inf])
    z = exp(-2j*pi*k/q)
    rhs = -log(1-z) - sum(z**b/b for b in range(1,q)) - mpf(1)/(2*q)
    print("   q,k",q,k,"|diff|", abs(lhs-rhs))

print("C2  sum_{d!=0} delta(2 pi i d x) = log x - psi(x) - 1/(2x)")
for x in (mpf(2), mpf(1)/3, mpf(5)/2):
    lhs = nsum(lambda d: dl(d*x)+dl(-d*x), [1,inf])
    print("   x",x,"|diff|", abs(lhs-(log(x)-digamma(x)-1/(2*x))))

print("C3  Ci(2 pi k) = (1/2) sum_n mu(n) [psi(nk) - log(nk) + 1/(2nk)]   (terms O(n^-2); N=20000)")
N=20000
mu=[0]+[int(moebius(n)) for n in range(1,N+1)]
for k in (1,2):
    s=mpf(0)
    for n in range(1,N+1):
        if mu[n]: s+=mu[n]*(digamma(n*k)-log(n*k)+mpf(1)/(2*n*k))
    print("   k",k,"series/2 - Ci =", s/2-ci(2*pi*k), " (expected size ~1/(12 N k^2) =", float(1/(12.0*N*k*k)),")")

print("C4  pi/2 - Si(2 pi k) = sum_{m odd} mu(m) chi_{-4}(m) T(2mk),  T(M)=sum_{l>=M} (-1)^l/(2l+1)")
def T(M): return pi/4 - sum(mpf((-1)**l)/(2*l+1) for l in range(M))
def chi4(m): return 0 if m%2==0 else (1 if m%4==1 else -1)
for k in (1,):
    # subtract the conditionally convergent leading part 1/(8mk), whose Moebius sum is 1/(8k L(1,chi)) = 1/(2 pi k)
    s=mpf(0); Nm=400
    run=mpf(0); l=0; Mcur=0
    for m in range(1,Nm+1):
        c=mu[m]*chi4(m)
        if c:
            M=2*m*k
            while Mcur<M:
                run+=mpf((-1)**Mcur)/(2*Mcur+1); Mcur+=1
            s+=c*((pi/4-run)-mpf(1)/(8*m*k))
    val=s+1/(2*pi*k)
    print("   k",k,"series - (pi/2 - Si) =", val-(pi/2-si(2*pi*k)), " (terms O(m^-3); Nm=400)")

print("C5  sum_k d(k) Ci(2 pi k) = (1+gamma-log(2 pi))/4, via sum_m beta(m), beta(m)=log m - psi(m) - 1/(2m)")
# sum_k d(k) (-2 Ci(2 pi k)) = sum_m beta(m) [C2 at x=m]; check the closed form of sum_m beta(m) by nsum
S=nsum(lambda m: log(m)-digamma(m)-1/(2*m), [1,inf])
print("   sum beta(m) - (log(2pi)-1-gamma)/2 =", S-(log(2*pi)-1-euler)/2)
K=3000; d=[0]*(K+1)
for a in range(1,K+1):
    for b in range(a,K+1,a): d[b]+=1
direct=sum(d[k]*ci(2*pi*k) for k in range(1,K+1))
tail=-(log(K)+2*euler+1)/(4*pi**2*K)   # leading tail of -sum_{k>K} d(k)/(2 pi k)^2
print("   direct K=3000 (+tail est.) - closed form =", direct+tail-(1+euler-log(2*pi))/4)

print("C6  note 13 contour formula: sum c_k Ein(2 pi i k), c=(1,1,-2) at k=(1,4,2)")
def Ein(z): return euler+log(z)+e1(z)
ks=((1,1),(4,1),(2,-2))
target=sum(c*Ein(2j*pi*k) for k,c in ks)
P=lambda w: sum(c*w**k for k,c in ks)
# (i) note 13 as written: (1/2 pi i) * ccw integral, principal log
f1=lambda th: P(exp(1j*th))/(1j*th)*1j          # dw/(w log w) = i dth/(i th), th in (-pi,pi)
I1=quad(f1, linspace(-pi,pi,9))/(2j*pi)
# (ii) corrected: ccw integral, arg w in (-2 pi,0), no prefactor
f2=lambda th: P(exp(1j*th))/(1j*th)*1j
I2=quad(f2, linspace(-2*pi,0,9))
print("   target", target)
print("   as written (1/2πi, principal branch):", I1, " |diff|", abs(I1-target))
print("   corrected (no prefactor, arg in (-2π,0)):", I2, " |diff|", abs(I2-target))

print("C7  Euler-Maclaurin truncation of the neighbour sum: best error vs e^{-2 pi (q-k)}")
mp.dps=60
for q,k in ((2,1),(3,1),(4,1),(5,1)):
    z = exp(-2j*pi*k/q)
    exact = -log(1-z) - sum(z**b/b for b in range(1,q)) - mpf(1)/(2*q) - dl(k)   # = sum_{n!=0} delta(...)
    def gder(r): return sum(binomial(r,l)*(-2j*pi*k)**(r-l)*(-1)**l*factorial(l) for l in range(r+1))
    best=None; acc=mpc(0)
    for j in range(1,60):
        acc += -bernoulli(2*j)/(factorial(2*j)*mpf(q)**(2*j))*gder(2*j-1)
        err=abs(acc-exact)
        if best is None or err<best[0]: best=(err,j)
    print("   q,k",q,k," best |err| %.3e at J=%d (pi-degree %d);  e^{-2pi(q-k)} = %.3e, e^{-2pi q} = %.3e"%(best[0],best[1],2*best[1]-1,float(exp(-2*pi*(q-k))),float(exp(-2*pi*q))))

print("C8  sum_k (-1)^k C(K,k) k^(M+1) delta(2 pi i k) = i^M (M+1)!/(2 pi)^(M+1) * int_0^inf (1-e^{-2 pi y})^K/(1-iy)^(M+2) dy")
mp.dps=40
for K,M in ((6,2),(9,4)):
    lhs=sum((-1)**k*binomial(K,k)*mpf(k)**(M+1)*dl(k) for k in range(1,K+1))
    rhs=1j**M*factorial(M+1)/(2*pi)**(M+1)*quad(lambda y:(1-exp(-2*pi*y))**K/(1-1j*y)**(M+2),[0,1,4,inf])
    print("   K,M",K,M,"|diff|",abs(lhs-rhs),"|form|",abs(lhs))
