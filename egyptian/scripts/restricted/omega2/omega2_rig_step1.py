# Rigorous (exact-integer) assembly of the Theorem 3 threshold, with independent coverage checks.
#
# Inputs
#   omega2_small_pools_100000.pkl      pool certificate (re-verified by omega2_small_verify.py)
#   WINFILE  output of `omega2_rig_window 2000 100000 - -v`: lines "p k lowest d_p"
#   RESULT lines of omega2_rig_window for (1e5,1e7] and of omega2_rig_ehtail for (1e7,4e9]
#
# What is done here
#  (1) gamma_G = 263/P_9 (exact).
#  (2) For p in (23,1e5]: c_p = exact Fraction sum of the chosen p-star weights.  For p in (2000,1e5]
#      also w_p = (1/p) sum_{s in W_p} 1/s exactly, where W_p = all primes in [lowest, p) (the C
#      program's window); the coverage of Z/p by subset sums of {s^-1 mod p : s in W_p} is re-checked
#      here with an independent numpy implementation.  Each min(c_p, w_p) is rounded UP to a multiple
#      of 10^-40 and summed exactly.
#  (3) Window sums (1e5,1e7] and the EH sum (1e7,4e9] are the exact integers D/2^96 from the C runs.
#  (4) The analytic tail beyond L = 4e9 (omega2_rig_analytic.py), as an exact rational upper bound.
# usage: python3 omega2_rig_step1.py WINFILE ANALYTIC_NUM/ANALYTIC_DEN RESULTFILE...
import sys, re, pickle
from math import prod
from fractions import Fraction
import numpy as np
from sympy import primerange

WINFILE = sys.argv[1]; ANALYTIC = Fraction(sys.argv[2]); RF = sys.argv[3:]
D = pickle.load(open("omega2_small_pools_100000.pkl", "rb"))
PS = list(primerange(2, 100001)); pos = {p: i for i, p in enumerate(PS)}
P9 = prod(primerange(2, 24))
gammaG = Fraction(263, P9)

def covers_numpy(p, res):
    S = np.zeros(p, dtype=bool); S[0] = True
    for r in res:
        S = S | np.roll(S, r)
    return bool(S.all())

win = {}
for line in open(WINFILE):
    if line.startswith("RESULT"): continue
    p, k, low, d = map(int, line.split())
    W = PS[pos[low]:pos[p]]
    assert len(W) == k and low > 23
    win[p] = W

UNIT = 10**40
def up(x):  # ceil(x * UNIT) as integer
    return -((-x.numerator * UNIT) // x.denominator)

tot_pool = 0; tot_mixed = 0; nwin = 0; nchk = 0
for p, lst in sorted(D["chosen"].items()):
    cp = sum(Fraction((prod(W) + p * sum(prod(W) // u for u in W)) // h, p * prod(W)) for h, W in lst)
    tot_pool += up(cp)
    if p > 2000:
        W = win[p]
        assert covers_numpy(p, [pow(s, -1, p) for s in W]), p
        nchk += 1
        wp = sum(Fraction(1, s) for s in W) / p
        m = min(cp, wp)
        if wp < cp: nwin += 1
    else:
        m = cp
    tot_mixed += up(m)
assert sorted(D["chosen"]) == PS[9:]
pool_only = Fraction(tot_pool, UNIT); mixed = Fraction(tot_mixed, UNIT)
print(f"gamma_G = 263/P9 = {float(gammaG):.9e}")
print(f"(23,1e5]: pools only <= {float(pool_only):.9e}; per-prime min(pool, window) <= {float(mixed):.9e} "
      f"({nwin} primes use the window; numpy coverage re-checked for {nchk} windows)")
total = gammaG + mixed
for f in RF:
    for line in open(f):
        m = re.search(r"RESULT.*?D=(\d+)", line)
        if m:
            b = Fraction(int(m.group(1)), 2**96)
            print(f"  {f}: {float(b):.9e}"); total += b
print(f"  analytic tail beyond 4e9: {float(ANALYTIC):.9e}")
total += ANALYTIC
print(f"ell_inf <= {float(total):.9e}  (exact rational upper bound; < 1.4e-4: {total < Fraction(14, 10**5)})")
print(f"exact: {total.numerator}/{total.denominator}"[:200])
