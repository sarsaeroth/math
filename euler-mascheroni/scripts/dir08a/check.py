# Test two stated identities of note 08a (no search):
# (1) int_0^inf e^-t log(t+c) dt = log c + e^c E1(c)
# (2) Ein(c) = gamma + log c + E1(c), Ein(c)=sum (-1)^{k+1} c^k/(k k!)
from mpmath import mp, quad, exp, log, e1, euler, nsum, factorial, inf
mp.dps = 30
for c in [mp.mpf(1), mp.mpf(2), mp.mpf('0.5')+1j]:
    lhs = quad(lambda t: exp(-t)*log(t+c), [0, inf])
    rhs = log(c) + exp(c)*e1(c)
    ein = nsum(lambda k: (-1)**(k+1)*c**k/(k*factorial(k)), [1, inf])
    print(c, abs(lhs-rhs), abs(ein-(euler+log(c)+e1(c))))
