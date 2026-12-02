from fractions import Fraction as F
from math import gcd, isqrt, pi, sqrt
from sympy import factorint, divisors, totient
# Hurwitz class number H(D), D>0, D ≡ 0,3 mod 4: count reduced forms of disc -D, weight 1/2 for ~x^2+y^2, 1/3 for ~x^2+xy+y^2
def H(D):
    if D==0: return F(-1,12)
    if D%4 in (1,2): return F(0)
    s=F(0)
    a=1
    while 3*a*a<=D:
        for b in range(-a+1,a+1):
            if (b*b+D)%(4*a)==0:
                c=(b*b+D)//(4*a)
                if c<a: continue
                if c==a and b<0: continue
                w=F(1)
                if a==b==c: w=F(1,3)
                elif b==0 and a==c: w=F(1,2)
                s+=w
        a+=1
    return s
def sigma(n): return sum(divisors(n))
bad=[]
for n in range(1,80):
    lhs=sum(H(4*n-t*t) for t in range(-isqrt(4*n),isqrt(4*n)+1))
    rhs=2*sigma(n)-sum(min(d,n//d) for d in divisors(n))
    if lhs!=rhs: bad.append(n)
print("Hurwitz relation failures n<80:",bad, " n=1 terms:",[H(4-t*t) for t in range(-2,3)])
# Gamma0(N) data
def leg(a,p):
    a%=p
    if a==0: return 0
    return 1 if pow(a,(p-1)//2,p)==1 else -1
def data(N):
    f=factorint(N); mu=N
    for p in f: mu=mu*(p+1)//p
    e2=0 if N%4==0 else 1
    e3=0 if N%9==0 else 1
    for p in f:
        if p==2: c2=1; c3=leg(-3,2) if False else -1
        else: c2=1+(1 if p%4==1 else -1)
        c3p = 1 if p==3 else (2 if p%3==1 else 0)
        if p!=2: e2*= c2
        e3*= c3p if p!=2 else 0
    # p=2: (-4/2)=0 → factor 1 ; (-3/2) = -1 → factor 0
    einf=sum(totient(gcd(d,N//d)) for d in divisors(N))
    return mu,e2,e3,einf
# check genus integrality from Brown eq: 2-2g-einf = -mu/6+e2/2+2e3/3
ok=True
for N in range(1,3000):
    mu,e2,e3,ei=data(N)
    two_minus_2g=F(-mu,6)+F(e2,2)+F(2*e3,3)+ei
    g=(2-two_minus_2g)/2
    if g.denominator!=1 or g<0: ok=False; print("bad",N,g); break
print("genus integral & >=0 for N<3000:",ok, "g0(11),g0(37),g0(389)=",[ (2-(F(-data(N)[0],6)+F(data(N)[1],2)+F(2*data(N)[2],3)+data(N)[3]))/2 for N in (11,37,389)])
X=10**6
import numpy as np
s2=s3=0
for N in range(1,X+1):
    pass
