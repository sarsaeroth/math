#!/usr/bin/env python3
"""Checks for Section 4 (the set E = {n : 2^n-1 powerful}, closure chain, Theorem O examples).
Exact integer arithmetic throughout.  Run: python3 check_powerful.py > check_powerful.out
"""
from sympy import factorint, primerange, n_order, divisors, isprime
import signal

def vp(x, p):
    c = 0
    while x and x % p == 0:
        x //= p
        c += 1
    return c

# (1) Key identity: for odd p and n with ord_p(2) | n:  v_p(2^n - 1) = w_p + v_p(n),
#     w_p = v_p(2^{p-1}-1).  Checked modulo p^6 for all p < 3000 and all multiples n = k*ord <= 20000
#     (valuations < 6 are exact; v_p(n) <= 1 here except small p where we raise the modulus).
bad = 0
cnt = 0
for p in primerange(3, 3000):
    d = n_order(2, p)
    M = p ** 8
    w = vp((pow(2, p - 1, M) - 1) % M, p)
    for n in range(d, 20001, d):
        lhs = vp((pow(2, n, M) - 1) % M, p)
        if w + vp(n, p) < 8 and lhs != w + vp(n, p):
            bad += 1
        cnt += 1
print("(1) v_p(2^n-1) = w_p + v_p(n): %d cases, %d failures" % (cnt, bad))

# (2) Theorem (description of E) checked directly on n <= 120 by complete factorisation of 2^n-1:
#     2^n-1 powerful  <=>  every non-Wieferich q with ord_q(2) | n divides n.
mism = []
for n in range(1, 121):
    f = factorint((1 << n) - 1)
    powerful = all(e >= 2 for e in f.values())
    crit = all((n % q == 0) or pow(2, q - 1, q * q) == 1 for q in f)  # q | 2^n-1 <=> ord_q | n
    if powerful != crit:
        mism.append(n)
    if powerful:
        print("    2^%d-1 is powerful" % n)
print("(2) E-description vs direct factorisation, n<=120: mismatches", mism)

# (3) closure chain from a = 2: m_{k+1} = lcm(m_k, prod{q non-Wieferich : ord_q(2) | m_k})
#     For m_1..m_4 the full factorisation of 2^{m_k}-1 restricted to ord | m_k is computable
#     for k <= 3; for m_4 we collect the forced primes from small divisors d of m_4 only (a lower bound).
from math import lcm
def forced(m, dmax=None, timeout=60):
    qs = set()
    for d in divisors(m):
        if dmax and d > dmax:
            continue
        N = (1 << d) - 1
        f = factorint(N)
        for q in f:
            if n_order(2, q) == d and pow(2, q - 1, q * q) != 1:
                qs.add(q)
    return qs
m = [2]
for k in range(3):
    Q = forced(m[-1])
    new = 1
    for q in Q:
        new *= q
    m.append(lcm(m[-1], new))
    print("(3) m_%d = %d = %s" % (k + 2, m[-1], factorint(m[-1])))
m4 = m[-1]
Q = forced(m4, dmax=130)
new = sorted(q for q in Q if m4 % q)
print("    primes forced into m_5 from divisors d<=130 of m_4: %d new primes, e.g. %s"
      % (len(new), new[:12]))
print("    hence omega(m_5) >= %d" % (len(factorint(m4)) + len(new)))
# Mersenne prime M127 is among them
M127 = (1 << 127) - 1
print("    M127 forced:", M127 in Q, "; M127 non-Wieferich:", pow(2, M127 - 1, M127 * M127) != 1)

# (4) Theorem O, numerical illustration: for primes q < 60, 2^{3q}-1 has a prime p not in {3,7}
#     with k not dividing v_p, for k = 2, 3, 5; and such p satisfy ord_p(2) in {q, 3q}.
from sympy import primerange as pr
ok = True
for q in pr(5, 60):
    f = factorint((1 << (3 * q)) - 1)
    for k in (2, 3, 5):
        ps = [p for p, e in f.items() if p not in (3, 7) and e % k]
        if not ps:
            ok = False
            print("    no witness for q=%d k=%d" % (q, k))
        for p in ps:
            assert n_order(2, p) in (q, 3 * q)
print("(4) Theorem O witnesses exist for all primes 5<=q<60, k in {2,3,5}:", ok)
