"""Campbell (arXiv:2402.02546) Conjecture 1:  R^5(e^{-pi sqrt(16/15)}) = sqrt(a^2+1) - a,
a = (8472 + 4875 sqrt3 - 3770 sqrt5 - 2175 sqrt15)/4.
Route: 1/R^5 - 11 - R^5 = x := (eta(t)/eta(5t))^6 (Ramanujan), t = 2i/sqrt15, q=e^{2 pi i t}.
j = (x^2+250x+3125)^3/x^5 (Gamma0(5) Hauptmodul).  Show y:=(x^2+250x+3125)^3/x^5 with x=2a-11
is a root of H_{-240}, equals j(t) numerically, and x is the matching root of the sextic."""
from fractions import Fraction as Fr
import mpmath as mp
from math import gcd, isqrt
mp.mp.dps = 120
# exact arithmetic in K = Q(sqrt3, sqrt5): element = (c1, c3, c5, c15)
def mul(u,v):
    a1,a3,a5,a15=u; b1,b3,b5,b15=v
    return (a1*b1+3*a3*b3+5*a5*b5+15*a15*b15,
            a1*b3+a3*b1+5*(a5*b15+a15*b5),
            a1*b5+a5*b1+3*(a3*b15+a15*b3),
            a1*b15+a15*b1+a3*b5+a5*b3)
def add(u,v): return tuple(x+y for x,y in zip(u,v))
def sc(c,u): return tuple(c*x for x in u)
def conj(u,s3,s5): a1,a3,a5,a15=u; return (a1,s3*a3,s5*a5,s3*s5*a15)
def inv(u):
    # multiply by the 3 nontrivial conjugates -> norm (rational)
    c=[conj(u,-1,1),conj(u,1,-1),conj(u,-1,-1)]
    p=mul(mul(c[0],c[1]),c[2]); n=mul(u,p)
    assert n[1]==n[2]==n[3]==0
    return sc(Fr(1)/n[0],p)
def num(u): return u[0]+u[1]*mp.sqrt(3)+u[2]*mp.sqrt(5)+u[3]*mp.sqrt(15)
one=(Fr(1),Fr(0),Fr(0),Fr(0))
a=(Fr(8472,4),Fr(4875,4),Fr(-3770,4),Fr(-2175,4))
x=add(sc(2,a),sc(-11,one))
# numeric side
t=2j/mp.sqrt(15); q=mp.exp(2j*mp.pi*t)
def eta(tau): return mp.exp(2j*mp.pi*tau/24)*mp.qp(mp.exp(2j*mp.pi*tau))
xnum=(eta(t)/eta(5*t))**6
def Rcf(q, N=400):
    v=mp.mpf(1)
    for k in range(N,0,-1): v=1+q**k/v
    return q**(mp.mpf(1)/5)/v
qq=mp.exp(-mp.pi*mp.sqrt(mp.mpf(16)/15))
R5=Rcf(qq)**5
print('R^5 numeric          ', mp.nstr(R5,40))
an=num(a); print('sqrt(a^2+1)-a        ', mp.nstr(mp.sqrt(an**2+1)-an,40))
print('x numeric (eta quot) ', mp.nstr(mp.re(xnum),40), ' imag', mp.nstr(mp.im(xnum),5))
print('2a-11                ', mp.nstr(num(x),40))
# y exactly
s=add(add(mul(x,x),sc(250,x)),sc(3125,one)); y=mul(mul(s,s),s)
x5=mul(mul(mul(mul(x,x),x),x),x); y=mul(y,inv(x5))
print('y exact in K:', y)
# Hilbert class polynomial H_{-240}
D=-240; forms=[]
for A in range(1,isqrt(-D//3)+1):
    for B in range(-A+1,A+1):
        if (B*B-D)%(4*A): continue
        C=(B*B-D)//(4*A)
        if C<A or (C==A and B<0): continue
        if gcd(gcd(A,abs(B)),C)!=1: continue
        forms.append((A,B,C))
print('reduced forms', forms)
roots=[mp.kleinj((-B+mp.sqrt(D))/(2*A))*1728 for A,B,C in forms]
poly=[mp.mpc(1)]
for r in roots:
    new=[mp.mpc(0)]*(len(poly)+1)
    for i,c in enumerate(poly): new[i]+=c; new[i+1]-=c*r
    poly=new
coef=[int(mp.nint(mp.re(c))) for c in poly]
maxerr=max(abs(mp.re(c)-k)+abs(mp.im(c)) for c,k in zip(poly,coef))
print('H coeffs', coef, ' max rounding err', mp.nstr(maxerr,3))
# exact check H(y)=0 in K
acc=(Fr(0),)*4; pw=one
for c in reversed(coef):
    acc=add(acc,sc(c,pw)); pw=mul(pw,y)
print('H(y) exact =', acc)
jt=mp.kleinj(t)*1728
print('j(t) numeric', mp.nstr(mp.re(jt),30),' y numeric', mp.nstr(num(y),30))
print('other roots of H:', [mp.nstr(mp.re(r),12) for r in roots])
# sextic roots for X: (X^2+250X+3125)^3 - j X^5
jn=num(y)
P=mp.polyroots([1,750,1*(3*3125+3*250**2),0,0,0,0] if False else None) if False else None
import numpy as np
c=[0]*7
# expand (X^2+250X+3125)^3
p1=[1,250,3125]; p3=np.polymul(np.polymul(p1,p1),p1).astype(object)
p3=list(p3); p3[1]-=0
sext=[mp.mpf(int(v)) for v in p3]; sext[1]-=jn  # X^5 coefficient (index1 in deg-6 list)
rts=mp.polyroots(sext,maxsteps=200,extraprec=200)
print('sextic roots', [mp.nstr(r,12) for r in rts])
print('min separation from x:', mp.nstr(min(abs(r-num(x)) for r in rts if abs(r-num(x))>1e-50),5))
