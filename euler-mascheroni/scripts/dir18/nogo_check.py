# Claim tested (consistency of Theorem 18.1 with a family it covers): Stieltjes remainders
# eps_n = (B_n delta - A_n)/n! satisfy (n! |eps_n|)^{1/n} -> infinity (i.e. >> K^n/n! for every K),
# as the theorem forces since delta is not algebraic... (here: just confirm the growth ~ (n/e) e^{-2sqrt n /n})
from mpmath import mp, quad, exp, inf, factorial, log, laguerre
mp.dps=60
for n in (10,20,40,80):
    eps=quad(lambda x: exp(-x)*laguerre(n,0,x)/(1+x),[0,1,5,20,80,inf])
    v=(factorial(n)*abs(eps))**(mp.mpf(1)/n)
    print(n, "(n!|eps_n|)^(1/n) =", float(v), "  n/e =", float(n/mp.e))
