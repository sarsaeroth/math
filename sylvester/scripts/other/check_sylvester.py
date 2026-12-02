#!/usr/bin/env python3
"""Checks for Section 5 (Sylvester's sequence).  Exact integer arithmetic.
Uses sylv_orbit_1e7.txt produced by ./sylv_orbit 10000000 (columns: p, m, t_p, k with 2s_k = 1 mod p or -1).
Run: python3 check_sylvester.py > check_sylvester.out
"""
from sympy import factorint, isprime
from fractions import Fraction

s = [None, 2]
for m in range(2, 10):
    s.append(s[-1] ** 2 - s[-1] + 1)

# Theorem A: residues
r8 = [None, 2]; r9 = [None, 2]; r5 = [None, 2]
for m in range(2, 2001):
    r8.append((r8[-1] ** 2 - r8[-1] + 1) % 8)
    r9.append((r9[-1] ** 2 - r9[-1] + 1) % 9)
    r5.append((r5[-1] ** 2 - r5[-1] + 1) % 5)
print("A: s_m mod 8 for m=2..2000 in {3 (m even), 7 (m odd)}:",
      all(r8[m] == (3 if m % 2 == 0 else 7) for m in range(2, 2001)))
print("A: s_m mod 9 == 7 for m=3..2000:", all(r9[m] == 7 for m in range(3, 2001)))
print("A: s_m mod 5 in {2,3} (non-residues) for all m<=2000:", all(r5[m] in (2, 3) for m in range(1, 2001)))
for m in range(2, 9):
    f = factorint(s[m])
    odd = [p for p, e in f.items() if e % 2]
    w712 = [p for p in odd if p % 12 == 7]
    w3 = [p for p, e in f.items() if e % 3 and p % 9 in (4, 7)]
    sq = all(e == 1 for e in f.values())
    print("   s_%d = %s ; odd-exp primes = 7 mod 12: %s ; 3-not-dividing-exp primes = 4,7 mod 9: %s ; squarefree %s"
          % (m, dict(f), w712, w3, sq))
    assert all(p % 3 == 1 for p in f) or m == 2

# Theorem C ingredients on the fully factored terms
print("\nC: sigma_m and N_m for m<=8 (s_m squarefree there):")
tot = Fraction(0)
for m in range(2, 9):
    f = factorint(s[m])
    sig = sum(Fraction(1, p) for p in f)
    tot += sig
    N = sum(s[m] // p for p in f)
    tp = {p: (s[m] // p) % p for p in f}
    print("   m=%d sigma=%.3e N_m=%d t_p=%s" % (m, float(sig), N, tp))
print("   sum_{m<=8} sigma_m = %.6f" % float(tot))

# identity t_p = q_p(s_m - 1) mod p, and Prop D, on all primes p < 1e7 in S
rows = [tuple(map(int, l.split())) for l in open("sylv_orbit_1e7.txt")]
bad = 0
for (p, m, t, k) in rows:
    if p > 10 ** 5:
        break
    P2 = p * p
    x = 2
    for _ in range(m - 1):
        x = (x * x - x + 1) % P2
    assert x % p == 0 and (x // p) % p == t
    # q_p(s_m - 1) = q_p(prod_{i<m} s_i) = sum q_p(s_i)
    q = 0
    y = 2
    for _ in range(m - 1):
        q = (q + ((pow(y, p - 1, P2) - 1) // p)) % p
        y = (y * y - y + 1) % P2
    if q != t:
        bad += 1
print("\nidentity t_p = q_p(s_m - 1) for p in S, p<1e5 (%d primes): failures %d"
      % (sum(1 for r in rows if r[0] < 10 ** 5), bad))
print("#{p in S, p < 1e7} =", len(rows), "; any t_p = 0 (p^2 | s_m):", [r for r in rows if r[2] == 0])
print("sum_{p in S, p<1e7} 1/p = %.5f" % sum(1.0 / r[0] for r in rows))
for c in [Fraction(1), Fraction(-1), Fraction(2), Fraction(1, 2), Fraction(3)]:
    hits = [r[0] for r in rows if (c.numerator - c.denominator * r[2]) % r[0] == 0]
    print("   t_p = %s mod p for p in S, p<1e7: %s" % (c, hits))

# Prop D: critical orbit c_j = 2^{2^j} f^j(1/2)
c = [None]
x = Fraction(1, 2)
for j in range(1, 7):
    x = x * x - x + 1
    assert (x * 2 ** (2 ** j)).denominator == 1
    c.append(int(x * 2 ** (2 ** j)))
print("\nD: c_1..c_5 =", c[1:6])
cc = [None, 3]
for j in range(1, 6):
    cc.append(cc[-1] ** 2 - 2 ** (2 ** j) * cc[-1] + 2 ** (2 ** (j + 1)))
print("   recurrence c_{j+1} = c_j^2 - 2^{2^j} c_j + 2^{2^{j+1}} agrees:", cc[1:7] == c[1:7])
crit = [r for r in rows if r[3] >= 0]
print("   primes p<1e7 with p | 2s_k-1 and p | s_m:", [(r[0], r[3], r[1]) for r in crit])
for (p, m, t, k) in crit:
    j = m - k
    P2 = p * p
    inv = pow(2 ** (2 ** j) % P2, -1, P2)
    lhs = s[m] % P2 if m < len(s) else None
    rhs = c[j] * inv % P2
    print("   p=%d k=%d m=%d j=%d: s_m mod p^2 = %s, c_j/2^{2^j} mod p^2 = %d, c_j = %d, p^2 | c_j: %s"
          % (p, k, m, j, lhs, rhs, c[j], c[j] % P2 == 0))
# general congruence check: whenever p | 2 s_k - 1 (any prime p < 2000, any k <= 40) then
# s_{k+j} = f^j(1/2) mod p^2 for j = 1..5
bad = 0; cnt = 0
from sympy import primerange
for p in primerange(3, 2000):
    P2 = p * p
    y = 2
    for k in range(1, 41):
        if (2 * y - 1) % p == 0:
            z = y
            fz = Fraction(1, 2)
            for j in range(1, 6):
                z = (z * z - z + 1) % P2
                fz = fz * fz - fz + 1
                cnt += 1
                if (z - fz.numerator * pow(fz.denominator, -1, P2)) % P2:
                    bad += 1
        y = (y * y - y + 1) % P2
print("   congruence s_{k+j} = f^j(1/2) mod p^2 when p | 2s_k-1: %d cases, %d failures" % (cnt, bad))
