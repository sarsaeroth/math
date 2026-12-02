# sph_lb.py -- lower bound for the number k of terms in 1 = sum_{n in S} 1/n, S distinct sphenic numbers,
# using the p-adic constraint: for every prime r, sum_{n in S, r | n} (n/r)^{-1} == 0 (mod r).
# Lagrangian: with v(n) = 1/n - 1/lam, sum_S v = 1 - k/lam <= M(lam) := max over admissible S of sum_S v,
# so k >= lam*(1 - M).  Upper bound for M (see README, 2026-12-01 "Lower bound 4,4xx" section):
#   large primes r > s0, where 2*p1*p2 > lam for the two smallest primes p1 < p2 above s0, so every term with
#   >= 2 large primes ("helper") has n > lam and v < 0.
#   M <= sum_{n: all primes <= s0} max(0, v(n)) + sum_{large r} max(Z_r, U_r - pen_r), where for the items
#   n = a*b*r (a < b <= s0): U_r = sum max(0, v), Z_r = max value of a subset with sum (ab)^{-1} == 0 mod r,
#   pen_r = min share of a helper's negative value (split equally among its <= 3 large primes).
# Usage: python3 sph_lb.py lam [lam2 ...]
import sys
from itertools import combinations
import numpy as np
from sympy import primerange, nextprime

def bound(lam):
    s0 = 2
    while True:
        p1 = nextprime(s0); p2 = nextprime(p1)
        if 2 * p1 * p2 > lam: break
        s0 = p1
    smallp = list(primerange(2, s0 + 1))
    Msmall = 0.0
    for a, b, c in combinations(smallp, 3):
        n = a * b * c
        if n < lam: Msmall += 1.0 / n - 1.0 / lam
    pairs = [(a * b) for a, b in combinations(smallp, 2)]
    large = list(primerange(s0 + 1, int(lam // 6) + 2))
    q1 = large[0]; q2 = large[1]; q3 = large[2]
    Mlarge = 0.0; gain = 0.0
    for r in large:
        items = [(1.0 / (ab * r) - 1.0 / lam, pow(ab, -1, r)) for ab in pairs]
        U = sum(v for v, _ in items if v > 0)
        if U <= 0: continue
        dp = np.full(r, -np.inf); dp[0] = 0.0
        for v, res in items:
            dp = np.maximum(dp, np.roll(dp, res) + v)
        Z = max(dp[0], 0.0)
        o1 = q1 if r != q1 else q2; o2 = q2 if r not in (q1, q2) else q3
        pen = min((1.0 / lam - 1.0 / (2 * r * o1)) / 2, (1.0 / lam - 1.0 / (r * o1 * o2)) / 3)
        b = max(Z, U - pen)
        Mlarge += b; gain += U - b
    M = Msmall + Mlarge + 1e-12
    return s0, M, lam * (1 - M), gain * lam

for a in sys.argv[1:]:
    lam = float(a)
    s0, M, kb, g = bound(lam)
    print("lam %.0f s0 %d M %.6f  k >= %.2f  (constraint gain %.1f terms)" % (lam, s0, M, kb, g), flush=True)
