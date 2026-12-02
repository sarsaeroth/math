# Two-sided forms for Gompertz delta.
# P in Q[t], deg N = 2s+u, with
#   (E)  e^{-t} P(t) = O(t^s)                       [Hermite, kills gamma]
#   (EJ) int_0^inf e^{-t} t^i P(t) dt = 0, i=-s..u-1 [regularized moments; i<0 convergent by (E)]
# Form G = int e^{-t} t^{-s} P/(1+t) = +-int e^{-t} t^u P/(1+t) = q*delta - p  (q,p in Q, no gamma).
# Claims tested: (i) Delta*|G| -> 0 (Delta = common denominator of q,p),
#                (ii) p-adic depth of (Delta q, Delta p) vs W_p grows ~ u!,
#                (iii) identity of the two representations (exactness check).
import sys
from fractions import Fraction as F
from math import factorial as fact, gcd, lcm, log
from mpmath import mp, mpf, e1, e, quad, inf, exp
mp.dps=300
DELTA = e*e1(1)
def H(k): return sum(F(1,i) for i in range(1,k+1))
def Lrat(k):  # rational part of regularized moment L(t^k)
    return F(fact(k)) if k>=0 else F((-1)**(-k-1))*H(-k-1)/fact(-k-1)
def solve_nullspace(rows, ncols):
    # exact Gaussian elimination, return one nullspace vector
    M=[r[:] for r in rows]; piv=[]; r=0
    for c in range(ncols):
        pr=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if pr is None: continue
        M[r],M[pr]=M[pr],M[r]; inv=1/M[r][c]; M[r]=[x*inv for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                f=M[i][c]; M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        piv.append(c); r+=1
    free=[c for c in range(ncols) if c not in piv]
    assert free, "no nullspace"
    fc=free[0]; v=[F(0)]*ncols; v[fc]=F(1)
    for i,c in enumerate(piv): v[c]=-M[i][fc]
    return v, len(free)
def build(s,u):
    N=2*s+u; rows=[]
    # (E): coefficient of t^m in e^{-t}P = sum_j p_j (-1)^{m-j}/(m-j)!  for m<s
    for m in range(s):
        rows.append([F((-1)**(m-j),fact(m-j)) if j<=m else F(0) for j in range(N+1)])
    for i in range(-s,u):
        rows.append([Lrat(i+j) for j in range(N+1)])
    P,nf=solve_nullspace(rows,N+1)
    return P,nf
def form(P,s):
    # G = L(Lambda/(1+t)), Lambda = t^{-s} P ; q = Lambda(-1); p = -L((Lambda-Lambda(-1))/(1+t))
    lam={j-s:c for j,c in enumerate(P)}
    q=sum(c*(1 if k%2==0 else -1) for k,c in lam.items())
    # (Lambda(t)-Lambda(-1))/(1+t) = sum_k lam_k (t^k - (-1)^k)/(1+t);
    # (t^k-(-1)^k)/(1+t) = sum_{i=0}^{k-1} (-1)^{k-1-i} t^i (k>0);  for k<0: t^k - (-1)^k = ... use t^{-m}:
    # (t^{-m} - (-1)^m)/(1+t) = -sum_{i=1}^{m} (-1)^{m-i} t^{-i}
    val=F(0)
    for k,c in lam.items():
        if k>0: val+=c*sum((-1)**(k-1-i)*Lrat(i) for i in range(k))
        elif k<0:
            m=-k; val+=c*(-sum((-1)**(m-i)*Lrat(-i) for i in range(1,m+1)))
    return q,-val
W=None
def depth(Q,Pn):
    global W
    if W is None: W=sum((-1)**k*fact(k) for k in range(500))
    n=1
    while n<120 and (Pn-Q*W)%fact(n+1)==0: n+=1
    return n
for (s,u) in [(1,1),(2,2),(3,3),(4,4),(6,6),(8,8),(10,10),(12,12),(4,12),(12,4),(8,16)]:
    P,nf=build(s,u)
    q,p=form(P,s)
    D=lcm(q.denominator,p.denominator); Q=int(q*D); Pn=int(p*D); g=gcd(Q,Pn); Q//=g; Pn//=g
    G=Q*DELTA-Pn
    # independent check via the polynomial-side integral  +-int e^{-t} t^u P/(1+t)
    num=quad(lambda t: exp(-t)*t**u*sum(float(0) if c==0 else mpf(c.numerator)/c.denominator*t**j for j,c in enumerate(P))/(1+t),[0,1,10,50,inf])
    ratio=float(num/((q*DELTA-p)) ) if q*DELTA!=p else 0
    print(f"s={s:2d} u={u:2d} nullity={nf} log10|G|={float(mp.log10(abs(G))):8.2f} log10|q|={log(abs(Q),10):7.1f} depth={depth(Q,Pn):3d} log10 u!={log(fact(u),10):5.1f} repr-ratio={ratio:+.6f}")
