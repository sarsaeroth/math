# Check for note 17, Prop. 17.2: generating function of the Stieltjes remainders.
# eps_n := int_0^oo e^{-x} L_n(x)/(1+x) dx  (L_n = Laguerre polynomial).
# Claim: sum_n eps_n t^n = delta(1/(1-t))/(1-t),  delta(w) = e^w E_1(w).
# Also: eps_n = L_n(-1)*delta - (rational), and eps_n ~ decays like exp(-2 sqrt n) (order of magnitude).
from mpmath import mp, mpf, quad, laguerre, e1, exp, taylor, inf, sqrt, log
mp.dps = 40
delta = lambda w: exp(w)*e1(w)
g = lambda t: delta(1/(1-t))/(1-t)
N = 12
coef = taylor(g, 0, N)
maxdiff = 0
for n in range(N+1):
    en = quad(lambda x: exp(-x)*laguerre(n, 0, x)/(1+x), [0, 1, 5, 20, 60, inf])
    maxdiff = max(maxdiff, abs(en - coef[n]))
    print(n, mp.nstr(en, 15), mp.nstr(coef[n], 15), mp.nstr(log(abs(en)) + 2*sqrt(n), 6))
print("max |eps_n - taylor coeff| =", mp.nstr(maxdiff, 5))
