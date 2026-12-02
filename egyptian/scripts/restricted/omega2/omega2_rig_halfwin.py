# For the reduction theorem (Theorem R): find p0 such that for every prime p >= p0 the interval (p/2, p)
# contains at least K_p = ceil(sqrt(4p-3)) primes (DdS-H window), resp. K_p = least K with K(K+1) >= 2p
# (Balandraud).  Exhaustive (numpy sieve) up to X, and analytically beyond X by [D10]:
#   #primes in (p/2, p) >= pi(p) - 1 - pi(p/2) >= p/(ln p - 1) - 1 - (p/2)/(ln(p/2) - 1.1)   (p/2 >= 60184),
#   and this is >= 2 sqrt(p) + 1 for p >= X (checked at X; every term is increasing relative to sqrt p, see
#   omega2_rig_analytic.py for the same monotonicity argument with theta = 1/2).
# usage: python3 omega2_rig_halfwin.py X
import sys, math
import numpy as np
from mpmath import iv
X = int(sys.argv[1])
s = np.ones(X + 1, dtype=bool); s[:2] = False
for i in range(2, math.isqrt(X) + 1):
    if s[i]: s[i*i::i] = False
pi = np.cumsum(s)
ps = np.nonzero(s)[0]
cnt = pi[ps - 1] - pi[ps // 2]          # primes in (p/2, p): pi(p-1) - pi(floor(p/2))
Kd = np.ceil(np.sqrt(4.0 * ps - 3)).astype(np.int64)
Kd = np.where((Kd - 1) ** 2 >= 4 * ps - 3, Kd - 1, Kd); Kd = np.where(Kd ** 2 < 4 * ps - 3, Kd + 1, Kd)
Kb = np.floor(np.sqrt(2.0 * ps)).astype(np.int64)
Kb = np.where(Kb * (Kb + 1) < 2 * ps, Kb + 1, Kb); Kb = np.where((Kb - 1) * Kb >= 2 * ps, Kb - 1, Kb)
for name, K in [("DdS-H ceil(sqrt(4p-3))", Kd), ("Balandraud K(K+1)>=2p", Kb)]:
    bad = ps[cnt < K]
    print(f"{name}: last failing prime <= {X}: {bad.max() if len(bad) else None}  -> p0 = next prime")
iv.prec = 100
x = iv.mpf(X); t = iv.log(x); th = iv.mpf(1) / 2
a = (iv.mpf("1.1") - iv.log(th) - th) / (1 - th)
g = (1 - th) * (1 - a / t) * x / t - 1 - 2 * iv.sqrt(x) - 1
print(f"analytic beyond X={X}: g(X) - 2sqrt(X) - 1 >= {float(g.a):.4e} (must be > 0): {g.a > 0}")
