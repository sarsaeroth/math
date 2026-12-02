# sph_lb_exact.py -- EXACT (rational / big-integer) version of sph_lb.py.
# Lower bound for k = |S| when 1 = sum_{n in S} 1/n, S a set of distinct sphenic numbers (n = pqr, p<q<r primes).
# All quantities are measured in "term units" w(n) = lam/n - 1 (= lam * (1/n - 1/lam)), so that
#     sum_{n in S} w(n) = lam - k,   hence   k >= lam - W   for any W >= max over admissible S of sum_S w.
# Admissible = for every prime r: sum_{n in S, r | n} (n/r)^{-1} == 0 (mod r)   (Lemma 1 in README).
# W = Wsmall + sum_{large r} max(Z_r, U_r - pen_r)  (Lemma 2 in README), every term an exact Fraction:
#   s0       : largest prime such that 2*q1*q2 > lam for the two primes q1 < q2 following s0 (q1,q2 = smallest large)
#   Wsmall   = sum_{n = abc, a<b<c <= s0, n < lam} w(n)
#   U_r      = sum_{a<b<=s0, abr < lam} w(abr)
#   Z_r      = max_{T subset of {ab : a<b<=s0}, sum_{ab in T} (ab)^{-1} == 0 mod r} sum_T w(abr)   (exact DP over Z/r)
#   pen_r    = min((1 - lam/(2 r o1))/2, (1 - lam/(r o1 o2))/3),  o1 < o2 the two smallest large primes != r
# Large r with 6r >= lam have all w <= 0 and contribute <= 0 (dropped).
# The DP uses, for fixed r, the common denominator Den_r = r * prod(primes <= s0); every w(abr)*Den_r is an integer,
# and the DP runs on numpy object arrays of Python ints (no floating point anywhere).
# Usage: python3 sph_lb_exact.py LAM [certfile]      (LAM a positive integer; default cert: sph_lb_exact_cert_LAM.txt)
import sys
from fractions import Fraction
from itertools import combinations
from math import prod
from multiprocessing import Pool
import numpy as np
from sympy import primerange, nextprime, isprime

LAM = int(sys.argv[1])


def setup(lam):
    s0 = 2
    while True:
        p1 = nextprime(s0); p2 = nextprime(p1)
        if 2 * p1 * p2 > lam: break
        s0 = p1
    smallp = list(primerange(2, s0 + 1))
    large = [r for r in primerange(s0 + 1, lam) if 6 * r < lam]
    q = list(primerange(s0 + 1, s0 + 1000))[:3]
    return s0, smallp, large, q


S0, SMALLP, LARGE, Q = setup(LAM)
PAIRS = [a * b for a, b in combinations(SMALLP, 2)]
P = prod(SMALLP)


def per_prime(r):
    den = r * P
    vals = [LAM * (den // (ab * r)) - den for ab in PAIRS]       # = den * w(ab r), exact integers
    U = sum(v for v in vals if v > 0)
    NEG = -(10 ** 9) * den                                        # sentinel; real states are > -len(PAIRS)*den
    dp = np.full(r, NEG, dtype=object); dp[0] = 0
    for ab, v in zip(PAIRS, vals):
        res = pow(ab, -1, r)
        sh = np.roll(dp, res)                                     # sh[x] = dp[x - res]
        dp = np.maximum(dp, sh + v)
    Znum = max(int(dp[0]), 0)
    assert Znum > -len(PAIRS) * den
    o1 = Q[0] if r != Q[0] else Q[1]
    o2 = Q[1] if r not in (Q[0], Q[1]) else Q[2]
    pen = min((1 - Fraction(LAM, 2 * r * o1)) / 2, (1 - Fraction(LAM, r * o1 * o2)) / 3)
    assert pen > 0
    Z = Fraction(Znum, den); Uf = Fraction(U, den)
    return r, Uf, Z, pen, max(Z, Uf - pen)


if __name__ == "__main__":
    cert = sys.argv[2] if len(sys.argv) > 2 else "sph_lb_exact_cert_%d.txt" % LAM
    assert 2 * Q[0] * Q[1] > LAM and all(isprime(x) for x in Q) and Q[0] > S0
    Wsmall = sum((Fraction(LAM, a * b * c) - 1 for a, b, c in combinations(SMALLP, 3) if a * b * c < LAM), Fraction(0))
    with Pool(3) as pool:
        rows = pool.map(per_prime, LARGE, chunksize=4)
    W = Wsmall + sum(row[4] for row in rows)
    kb = LAM - W
    gain = sum(row[1] - row[4] for row in rows)
    with open(cert, "w") as f:
        f.write("# sph_lb_exact certificate. Units: w(n) = lam/n - 1. Check with sph_lb_exact_check.py %s\n" % cert)
        f.write("lam %d\ns0 %d\nWsmall %s\n" % (LAM, S0, Wsmall))
        f.write("# r U_r Z_r pen_r bound_r=max(Z_r,U_r-pen_r)   (exact fractions)\n")
        for r, U, Z, pen, b in rows:
            f.write("%d %s %s %s %s\n" % (r, U, Z, pen, b))
        f.write("W %s\n" % W)
        f.write("kbound %s\n" % kb)
    import math
    print("lam %d s0 %d  W = %.6f  lam - W = %.6f (exact Fraction in cert)  =>  k >= %d   (constraint gain %.2f terms; cert %s)"
          % (LAM, S0, float(W), float(kb), math.ceil(kb), float(gain), cert), flush=True)
