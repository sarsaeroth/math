#!/usr/bin/env python3
"""Lower bound for omega(m_5) in the closure chain from a = 2 (Section 4).
m_4 = 2*3*7*43*127*337*5419.  A prime q enters m_5 iff q is non-Wieferich, ord_q(2) | m_4, q not | m_4.
We (i) fully factor 2^d-1 for divisors d <= 130 and (ii) search primes q = 1 + k*d < 4e8 for
every divisor d > 130 with 2^d = 1 mod q (then ord_q(2) | d | m_4).  Exact arithmetic."""
from sympy import factorint, divisors, n_order, isprime
m4 = 2*3*7*43*127*337*5419
found = set()
for d in divisors(m4):
    if d <= 130:
        for q in factorint((1 << d) - 1):
            found.add(q)
    else:
        B = 4 * 10**8
        q = d + 1
        while q < B:
            if pow(2, d, q) == 1 and isprime(q):
                found.add(q)
            q += d
new = sorted(q for q in found if m4 % q and pow(2, q-1, q*q) != 1)
wie = sorted(q for q in found if pow(2, q-1, q*q) == 1)
print("new primes forced into m_5 (found):", len(new))
print([q for q in new if q < 10**12], "+", len([q for q in new if q >= 10**12]), "larger")
print("Wieferich primes met:", wie)
print("omega(m_5) >=", 7 + len(new), "; 2^omega - 1 - 2 omega >=", 2**(7+len(new)) - 1 - 2*(7+len(new)))
