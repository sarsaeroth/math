# Claims tested:
# (1) delta(2 pi i k) = e^{z}E1(z) at z=2 pi i k equals -int_0^1 psi(1+a) e^{-2 pi i k a} da   (k != 0)
# (2) sum_{k>=1} Ci(2 pi k) = 1/4 - gamma/2
from mpmath import mp, e1, exp, pi, quad, digamma, ci, nsum, inf, euler, mpc
mp.dps=30
for k in (1,2,3,-1):
    z=2j*pi*k
    lhs=exp(z)*e1(z)
    rhs=-quad(lambda a: digamma(1+a)*exp(-2j*pi*k*a),[0,1])
    print("k",k,"|diff|",abs(lhs-rhs))
S=nsum(lambda k: ci(2*pi*k),[1,inf])
print("sum Ci(2pi k) - (1/4 - gamma/2) =", S-(mp.mpf(1)/4-euler/2))
