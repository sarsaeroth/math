# Rigorous analytic bound for the Erdos-Heilbronn tail sum_{p > L} u_p, u_p <= (1/p) sum_{s in W_p} 1/s,
# W_p = the K_p = isqrt(4p-3)+1 largest primes below p.  Interval arithmetic (mpmath.iv), outward rounding.
#
# Explicit prime-counting inputs (all unconditional):
#  [RS62]  Rosser-Schoenfeld, Illinois J. Math 6 (1962), Cor. 1, (3.6):  pi(x) < 1.25506 x / ln x  for x > 1.
#  [D10]   Dusart, "Estimates of some functions over primes without R.H." (arXiv:1002.0442, 2010),
#          Cor. 5.3 (= Thm 6.9 in the 2018 Ramanujan J. version):
#             pi(x) >= x / (ln x - 1)    for x >= 5393,
#             pi(x) <= x / (ln x - 1.1)  for x >= 60184.
#
# Chain (theta = window fraction, theta = 0.9 as in Theorem 3, and theta = 0.99 for a sharper constant):
#  (i)  For p >= L the K_p largest primes below p are >= theta*p:
#       #primes in [theta p, p) >= pi(p) - 1 - pi(theta p) >= p/(ln p - 1) - 1 - theta p/(ln(theta p) - 1.1) =: g(p),
#       and g(p) >= 2 sqrt(p) + 1 >= K_p.  Check: with t = ln p,
#       g(p)/p + 1/p = [ (t - 1.1 + ln theta) - theta (t - 1) ] / ((t-1)(t - 1.1 + ln theta))
#                    >= (1-theta)(t - a)/t^2 ,   a = (1.1 - ln theta - theta)/(1-theta),
#       so g(p) >= (1-theta)(1 - a/t) p/t - 1, and p/t / sqrt(p) = sqrt(p)/ln p is increasing; we check the
#       inequality at p = L with intervals and note every factor is increasing in p.
#  (ii) u_p <= K_p / (theta p^2) <= (2 sqrt p + 1)/(theta p^2) = c p^{-3/2},  c = (2 + L^{-1/2})/theta.
#  (iii) Partial summation (f(t) = c t^{-3/2} decreasing, f(t) pi(t) -> 0):
#       sum_{p > L} f(p) = -f(L) pi(L) + int_L^oo pi(t) (-f'(t)) dt <= int_L^oo pi(t) (3c/2) t^{-5/2} dt
#       [RS62]: <= (3c/2)(1.25506/ln L) * 2 L^{-1/2} = 3 * 1.25506 c / (sqrt(L) ln L)
#       [D10] : <= 3 c / (sqrt(L) (ln L - 1.1))          (uses pi(t) <= t/(ln t - 1.1) <= t/(ln L - 1.1)).
# Balandraud variant (window primes > p/2, so A cap -A is empty): K_p = least K with K(K+1) >= 2p,
#   K_p <= sqrt(2p) + 1, and (ii) becomes c = (sqrt 2 + L^{-1/2})/theta; (i) is checked with sqrt(2p)+1.
# usage: python3 omega2_rig_analytic.py [L]
import sys
from fractions import Fraction
from mpmath import iv
from mpmath.libmp.libmpf import to_rational
def hi(x):  # exact rational upper endpoint of an iv interval
    n, d = to_rational(x._mpi_[1]); return Fraction(n, d)
iv.prec = 120
L = int(sys.argv[1]) if len(sys.argv) > 1 else 4 * 10**9
assert L >= 60184 * 10
Li = iv.mpf(L); t = iv.log(Li); sq = iv.sqrt(Li)
out = {}
for mode, theta_s in [("DdSH", "0.9"), ("DdSH", "0.99"), ("Bal", "0.9"), ("Bal", "0.99")]:
    kk = iv.mpf(2) if mode == "DdSH" else iv.sqrt(iv.mpf(2))
    th = iv.mpf(Fraction(theta_s).numerator) / Fraction(theta_s).denominator
    a = (iv.mpf("1.1") - iv.log(th) - th) / (1 - th)
    gL = (1 - th) * (1 - a / t) * Li / t - 1
    dmar = gL - kk * sq - 1
    ok_i = dmar.a > 0 and (1 - a / t).a > 0
    c = (kk + 1 / sq) / th
    rs = 3 * iv.mpf("1.25506") * c / (sq * t)
    du = 3 * c / (sq * (t - iv.mpf("1.1")))
    print(f"{mode} theta={theta_s}: (i) g(L) - (kk sqrt(L) + 1) >= {float(dmar.a):.4e} -> {ok_i};  c <= {float(c.b):.7f}")
    print(f"   tail [RS62] <= {float(rs.b):.6e}    tail [D10] <= {float(du.b):.6e}")
    assert ok_i
    out[(mode, theta_s)] = (hi(rs), hi(du))
# exact rational upper bounds: the one used for Theorem 3 as stated (DdSH, theta = 0.9, RS62), and the sharper ones
print("ANALYTIC_DdSH_RS62_0.9", out[("DdSH", "0.9")][0])
print("ANALYTIC_DdSH_D10_0.99", out[("DdSH", "0.99")][1])
print("ANALYTIC_Bal_D10_0.99", out[("Bal", "0.99")][1])
