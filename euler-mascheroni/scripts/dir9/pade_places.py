# Claim tested: for Stieltjes CF convergents A_n/B_n of delta = int_0^inf e^-t/(1+t) dt
# (delta = 1/(2 - 1/(4 - 4/(6 - 9/(8 - ...))))),
#  (i) |B_n*delta - A_n| ~ n! * exp(-2 sqrt n) up to slowly varying factors  (archimedean: LARGE)
#  (ii) B_n*S_N - A_n (S_N = sum_{k<N} (-1)^k k!, N large) is divisible by most of n!  (p-adic: SMALL)
from mpmath import mp, quad, exp, inf, log, sqrt, factorial, mpf
from math import gcd, factorial as fact
mp.dps = 400
delta = quad(lambda t: exp(-t)/(1+t), [0, inf])
A = [0, 1]; B = [1, 2]
for n in range(2, 41):
    A.append(2*n*A[-1] - (n-1)**2*A[-2]); B.append(2*n*B[-1] - (n-1)**2*B[-2])
N = 200; S = sum((-1)**k*fact(k) for k in range(N))
for n in (5, 10, 20, 30, 40):
    err = B[n]*delta - A[n]
    lr = float(log(abs(err)) - log(factorial(n)) + 2*sqrt(n))
    r = B[n]*S - A[n]; g = gcd(r, fact(n))
    print(f"n={n:2d} log|B d - A| - log n! + 2sqrt(n) = {lr:7.3f}   log(n!/gcd(B S_N - A, n!)) = {float(log(mpf(fact(n))/g)):6.2f}  (log n! = {float(log(factorial(n))):6.1f})")
