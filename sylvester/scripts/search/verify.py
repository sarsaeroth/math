#!/usr/bin/env python3
"""Independent check with Python big integers / plain modular arithmetic.
usage: verify.py file [file...]  -- lines 'p n q ...' ; checks
  (1) s_n == 0 mod p and s_n == q*p mod p^2 (iterating mod p^2 exactly),
  (2) n is the FIRST index with p | s_n,
  (3) for small n (<= 20), also against the exact big integer s_n."""
import sys
exact = [None, 2]
for i in range(2, 21): exact.append(exact[-1]**2 - exact[-1] + 1)
bad = cnt = 0
for fn in sys.argv[1:]:
    for line in open(fn):
        if line.startswith('#') or not line.strip(): continue
        f = line.split(); p, n, q = int(f[0]), int(f[1]), int(f[2])
        m = p * p; x = 2 % m; first = None
        for k in range(1, n + 1):
            if x % p == 0 and first is None: first = k
            if k < n: x = (x * x - x + 1) % m
        ok = (x % p == 0) and (x == q * p) and first == n
        if n <= 20: ok = ok and exact[n] % m == q * p
        cnt += 1
        if not ok: bad += 1; print("MISMATCH", line.strip())
print(f"verified {cnt} lines, {bad} mismatches")
