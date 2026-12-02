#!/usr/bin/env python3
"""Brute-force (set-based orbit) list of primes p < LIM dividing some s_n,
compared against search B output.  usage: brute_check.py LIM searchB_output"""
import sys
from sympy import primerange
LIM = int(sys.argv[1]); res = {}
for p in primerange(2, LIM):
    seen = set(); x = 2 % p; n = 1
    while x not in seen:
        if x == 0: res[p] = n; break
        seen.add(x); x = (x * x - x + 1) % p; n += 1
B = {}
for line in open(sys.argv[2]):
    if line.startswith('#'): continue
    f = line.split(); p = int(f[0])
    if p < LIM: B[p] = int(f[1])
B[2] = 1  # p=2 is handled analytically (2 = s_1), not by searchB
print("brute:", len(res), "searchB:", len(B), "identical:", res == B)
