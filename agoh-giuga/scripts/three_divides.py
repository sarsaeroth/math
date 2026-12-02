"""Claim (preprint Remark 8.5): a counterexample n with 3 | n needs
1/3 + sum of 1/q over primes q = 2 mod 3 to exceed 2.  Count how many such primes are needed.
Segmented sieve; float sums with Kahan-free numpy pairwise sums (error << 1e-9)."""
import numpy as np, sys
LIM = int(float(sys.argv[1])) if len(sys.argv) > 1 else 4 * 10**9
SEG = 2 * 10**7
def small_primes(n):
    s = np.ones(n + 1, dtype=bool); s[:2] = False
    for i in range(2, int(n**0.5) + 1):
        if s[i]: s[i*i::i] = False
    return np.nonzero(s)[0]
base = small_primes(int(LIM**0.5) + 1)
total = 1.0 / 3; count = 1
lo = 2
while lo < LIM:
    hi = min(lo + SEG, LIM)
    s = np.ones(hi - lo, dtype=bool)
    for p in base:
        if p * p >= hi: break
        st = max(p * p, ((lo + p - 1) // p) * p)
        s[st - lo::p] = False
    q = np.nonzero(s)[0] + lo
    q = q[q % 3 == 2]; q = q[q > 2]
    cs = total + np.cumsum(1.0 / q)
    if cs[-1] > 2.0 - 1e-9:
        m = int(np.searchsorted(cs, 2.0 - 1e-9, side='right'))
        print(f"sum exceeds 2 at prime {q[m]}; omega >= {count + m + 1}")
        break
    total = float(cs[-1]); count += len(q); lo = hi
else:
    print(f"not reached by {LIM}: sum {total:.6f}, count {count}")
