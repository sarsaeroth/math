# Complementary space: D_a := q^{C_a}(phi U_b - Psi V_b)/(q)_inf  (the two Durfee terms with a relative minus sign).
# Test: D_a(-1/tau) lies in the span of the OTHER parity pieces of Y_c(tau/4) (odd for c=1,4; even for c=2,3).
from modlib import *
import random
from mpmath import sin, nstr
random.seed(2)
def DC(a,tau):
    d=C3[a]; q=e(tau)
    A=q**d['s']*qp(q,q*q,+1)**3*Theta(a,q**4)
    B=2*q**d['sp']*qp(q*q,q*q,+1)**3*Theta(d['ap'],-q)
    return e(tau*mpf(d['C'].numerator)/d['C'].denominator)*(A-B)/qp(q,q)
taus=[mpc(random.uniform(-0.4,0.4),random.uniform(0.8,1.4)) for _ in range(12)]
names=[(c,par) for c in (1,2,3,4) for par in (0,1)]
funcs=[(lambda t,c=c,par=par: piece(c,par,t/4)) for (c,par) in names]
for a in (1,2,3,4):
    x,res=lstsq(funcs,lambda t:DC(a,-1/t),taus)
    print('a=%d residual %s :'%(a,nstr(res,3)),[(nm,nstr(v.real/(mpf(2)/3*sin(2*pi*a*nm[0]/9)),6)) for nm,v in zip(names,x) if abs(v)>1e-25])
