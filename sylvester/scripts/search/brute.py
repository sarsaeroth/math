#!/usr/bin/env python3
"""Brute force: for each odd prime p < LIM, iterate c -> c^2-c+1 mod p^2 from 1/2,
find k with p | c_k (set-based cycle detection mod p), record q = c_k/p mod p and
C_k mod p^2 computed from exact integers when small. Compare with searchC output.
usage: brute.py LIM searchC_output"""
import sys
from sympy import primerange
LIM = int(sys.argv[1]); res = {}
for p in primerange(3, LIM):
    m = p * p; x = (m + 1) // 2; seen = set(); k = 0
    while x % p not in seen:
        seen.add(x % p); x = (x * x - x + 1) % m; k += 1
        if x % p == 0:
            r = pow(4, 2 ** (k - 1), m) * x % m
            res[p] = (k, (x // p) % p, r // p); break
C = {}
for line in open(sys.argv[2]):
    if line.startswith('#'): continue
    f = line.split(); p = int(f[0])
    if p < LIM: C[p] = (int(f[1]), int(f[2]), int(f[3]))
print("brute:", len(res), "searchC:", len(C), "identical:", res == C)
# exact C_k check for small k
Ck = [None]; c = __import__('fractions').Fraction(1, 2)
for k in range(1, 9):
    c = c * c - c + 1; Ck.append(int(c * 4 ** (2 ** (k - 1))))
print("C_1..C_5:", Ck[1:6])
bad = [p for p, (k, q, r) in res.items() if k <= 8 and Ck[k] % (p * p) != p * r]
print("primes with k<=8 checked against exact C_k mod p^2; mismatches:", bad)
