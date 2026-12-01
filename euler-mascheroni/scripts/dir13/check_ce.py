# Claims tested (derived identities, not searches):
#  C: delta_s = e*pi/sin(pi s) - e*Gamma(s)*glow(1-s,1), glow(a,1)=sum (-1)^k/(k!(a+k))
#  E: delta + e^2*K_med = 2e*Shi(1), K_med = PV int_0^inf e^{-t}/(1-t) dt
from mpmath import mp, quad, exp, inf, pi, sin, gamma, nsum, factorial, e, shi, mpf
mp.dps=40
for s in (mpf(1)/2, mpf(1)/3, mpf(3)/4):
    lhs=quad(lambda t: exp(-t)*t**(s-1)/(1+t),[0,1,inf])
    glow=nsum(lambda k:(-1)**k/(factorial(k)*(1-s+k)),[0,inf])
    print("C s=",s, lhs - (e*pi/sin(pi*s) - e*gamma(s)*glow))
delta=quad(lambda t: exp(-t)/(1+t),[0,inf])
eps=mpf(10)**-30
Kmed=quad(lambda t: exp(-t)/(1-t),[0,1-eps]) + quad(lambda t: exp(-t)/(1-t),[1+eps,2,inf])
Kmed2=quad(lambda u:(exp(-1+u)-exp(-1-u))/u,[0,1]) + quad(lambda t: exp(-t)/(1-t),[2,inf])  # symmetric PV
print("E residual:", delta + e**2*Kmed2 - 2*e*shi(1))
