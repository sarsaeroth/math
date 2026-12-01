#!/usr/bin/env python3
"""Checks for Theorem 1 (NW(x)+SW(x) >= (5/4-o(1)) log2 x) and its lemmas.
All arithmetic is exact (Python integers); numpy only for the phi-sieve counts.
Run: python3 check_thm1.py > check_thm1.out
"""
import sys
from math import gcd, log2
from sympy import factorint, primerange, n_order, mobius, divisors, primefactors, isprime
import numpy as np

def is_sqfree(n):
    return all(e == 1 for e in factorint(n).values())

def phi_n_at2(n):
    """Phi_n(2) exactly via prod_{d|n} (2^d-1)^{mu(n/d)}."""
    num, den = 1, 1
    for d in divisors(n):
        m = mobius(n // d)
        if m == 1:
            num *= (1 << d) - 1
        elif m == -1:
            den *= (1 << d) - 1
    assert num % den == 0
    return num // den

def family(n):
    if n > 1 and is_sqfree(n):
        return 'sf'
    if n % 4 == 0 and (n // 4) % 2 == 1 and is_sqfree(n // 4):
        return '4m'
    return None

# (a) residues of Phi_n(2) mod 4 / mod 8, and Phi_n(2) = 1 mod 8 outside the families
bad = []
NMAX = 1500
for n in range(2, NMAX + 1):
    v = phi_n_at2(n)
    f = family(n)
    if f == 'sf' and v % 4 != 3:
        bad.append(('sf', n))
    if f == '4m' and v % 8 != 5:
        bad.append(('4m', n))
    if f is None and n >= 3 and v % 8 != 1:
        bad.append(('other', n, v % 8))
print("(a) residue check n<=%d, failures:" % NMAX, bad)

# (b) non-primitive part r in {1, P(n)}, exponent exactly 1; exceptions = r present
exc = []
bad = []
for n in range(3, NMAX + 1):
    f = family(n)
    if f is None:
        continue
    v = phi_n_at2(n)
    P = max(primefactors(n))
    for q in primefactors(n):
        if v % q == 0:
            if q != P:
                bad.append(('nonmax', n, q))
            if v % (q * q) == 0:
                bad.append(('sq', n, q))
            exc.append((n, q))
print("(b) r-part failures:", bad)
# every exception has n = P^k * ord_P(2); in the families k = 1 (sf) or (P odd, so k=1 always)
badexc = [(n, q) for (n, q) in exc if n != q * n_order(2, q)]
print("    exceptional n (r=P(n) divides Phi_n(2)) up to %d: %d, all of form P*ord_P(2): %s"
      % (NMAX, len(exc), badexc == []))

# (c) LTE: w_p = v_p(2^{p-1}-1) = v_p(2^{ord}-1) = v_p(Phi_ord(2)) for primes p < 2*10^5
def vp(x, p):
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c
bad = []
for p in primerange(3, 200000):
    d = n_order(2, p)
    # compute valuations modulo p^4 (enough: valuations <=3 are detected exactly)
    M = p ** 4
    a = (pow(2, p - 1, M) - 1) % M
    b = (pow(2, d, M) - 1) % M
    va = vp(a, p) if a else 4
    vb = vp(b, p) if b else 4
    if va != vb:
        bad.append(p)
print("(c) LTE w_p = v_p(2^ord-1) for p<2e5, failures:", bad)
wief = [p for p in primerange(3, 200000) if pow(2, p - 1, p * p) == 1]
print("    Wieferich primes < 2e5:", wief)

# (d) mechanism, explicitly: for every family n with phi(n) <= Y, factor P_n, collect the
#     primitive primes with odd exponent, check they are pairwise distinct across n,
#     non-Wieferich (exponent 1) here, and p <= 3.47 * 2^phi(n).
from sympy import totient
Y = 64
found = {}
nocert = []
for n in range(2, 2000):
    f = family(n)
    if f is None or totient(n) > Y:
        continue
    v = phi_n_at2(n)
    P = max(primefactors(n))
    r = P if v % P == 0 else 1
    Pn = v // r
    fac = factorint(Pn)
    odd = [p for p, e in fac.items() if e % 2 == 1]
    if not odd:
        nocert.append((n, f, r, r % 8))
        continue
    for p in odd:
        assert n_order(2, p) == n
        assert p not in found
        assert p <= 3.47 * 2 ** int(totient(n))
        found[p] = (n, fac[p], pow(2, p - 1, p * p) != 1)
print("(d) phi(n)<=%d: %d family n give an odd-exponent primitive prime; n with no certificate: %s"
      % (Y, len(set(v[0] for v in found.values())), nocert))
print("    all such primes non-Wieferich:", all(v[2] for v in found.values()),
      "; exponents seen:", sorted(set(v[1] for v in found.values())))
nfam = sum(1 for n in range(2, 2000) if family(n) and totient(n) <= Y)
print("    #family n with phi(n)<=%d: %d ; (5/4)*%d = %.1f" % (Y, nfam, Y, 1.25 * Y))
# check exceptions in the families are exactly r = 3 mod 4 (sf) / r = 5 mod 8 (4m) with P_n a square
for (n, f, r, r8) in nocert:
    print("    no-certificate n=%d family=%s r=%d (r mod 8 = %d)" % (n, f, r, r8))

# (e) asymptotic counts #{n sf>1: phi(n)<=y} ~ y and #{n=4m: phi(n)<=y} ~ y/4
for y in [10 ** 4, 10 ** 5, 10 ** 6]:
    L = 12 * y  # n/phi(n) < 12 for all n < 10^30, so n <= 12y suffices
    phi = np.arange(L + 1, dtype=np.int64)
    sf = np.ones(L + 1, dtype=bool)
    for p in primerange(2, L + 1):
        phi[p::p] -= phi[p::p] // p
        if p * p <= L:
            sf[p * p::p * p] = False
    idx = np.arange(L + 1)
    A = int(np.sum(sf[2:] & (phi[2:] <= y)))
    odd_sf = sf & (idx % 2 == 1)
    # n = 4m, m odd squarefree: phi(4m) = 2 phi(m) <= y
    B = int(np.sum(odd_sf[1:] & (2 * phi[1:] <= y)))
    print("(e) y=%d: #sf n>1 with phi<=y: %d (ratio %.5f); #4m: %d (ratio %.5f); total/y = %.5f"
          % (y, A, A / y, B, B / y, (A + B) / y))
