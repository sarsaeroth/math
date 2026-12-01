"""Hidden-saving test for Van Assche-Wolfs (arXiv:2404.09799) forms at x=1.
Prop 2.5 (type-I modified, Thm 1.2) and Prop 2.2 (type-I = Rivoal-equivalent).
Form: F1 - F2*gamma (small).  Integer version: Q = n! d_n F2, P = n! d_n F1.
Saving g = gcd(P, Q).  Reports log g / log(n! d_n) and quality r.
"""
import sys
from fractions import Fraction as Fr
from math import comb, factorial, gcd, log
import mpmath as mp
mp.mp.dps = 600
G = mp.euler

def lcm_upto(n):
    L = 1
    for k in range(2, n + 1):
        L = L * k // gcd(L, k)
    return L

def harm(n):
    H = [Fr(0)]
    for j in range(1, n + 1):
        H.append(H[-1] + Fr(1, j))
    return H

def forms(n, which):
    H = harm(2 * n + 2)
    F1 = Fr(0); F2 = Fr(0)
    for k in range(n + 1):
        c = Fr(comb(n, k) ** 2, factorial(k))
        if which == "I":       # Prop 2.5
            c2 = c * comb(n + k, k)
            F2 += c2
            F1 += c2 * (3 * H[k] - 2 * H[n - k])
            s = sum(Fr(comb(n + k, n - l) * (-1) ** l, l) for l in range(1, n + 1))
            F1 += c * s
        else:                  # Prop 2.2
            F2 += c
            F1 += c * (3 * H[k] - 2 * H[n - k])
    return F1, F2

which = sys.argv[1] if len(sys.argv) > 1 else "I"
for n in [10, 20, 40, 60, 80, 100, 140, 200]:
    F1, F2 = forms(n, which)
    d = lcm_upto(n)
    base = factorial(n) * d
    P = F1 * base; Q = F2 * base
    assert P.denominator == 1 and Q.denominator == 1, (n, P.denominator, Q.denominator)
    P = P.numerator; Q = Q.numerator
    g = gcd(P, Q)
    # true denominators of F1, F2
    den1 = F1.denominator; den2 = F2.denominator
    L = mp.mpf(Q) * G - mp.mpf(P)
    lnL = float(mp.log(abs(L)))
    lnQ = float(mp.log(Q))
    lnbase = log(factorial(n)) + float(mp.log(d))
    lg = float(mp.log(g))
    r = -lnL / lnQ
    r2 = -(lnL - lg) / (lnQ - lg)
    print(f"{which} n={n:4d} lnL={lnL:9.1f} lnQ={lnQ:8.1f} log g/log(n!d_n)={lg/lnbase:6.3f}"
          f" ln g={lg:7.1f} ln(n!d_n/den(F1))={lnbase-float(mp.log(den1)):6.1f}"
          f" ln(n!/den(F2))={log(factorial(n))-float(mp.log(den2)):6.1f} r={r:+.4f} r_sav={r2:+.4f}",
          flush=True)
