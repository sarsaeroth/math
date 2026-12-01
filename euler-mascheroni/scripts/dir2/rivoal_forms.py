"""Rivoal (2012) Prop. 4 linear forms at z=-1: L_n = a_n + b_n e^{-1} + c_n E(-1),
E(-1) = sum (-1)^m/(m m!) = -(gamma + delta/e).  Exact rational coefficients."""
from fractions import Fraction as Fr
from math import comb, factorial, lcm, log
import mpmath as mp, sys
mp.mp.dps = 2500
E1 = mp.nsum(lambda m: (-1)**int(m)/(m*mp.factorial(m)), [1, mp.inf])
EM1 = mp.e**-1
def I(k):  # int_0^1 e^{-t} t^k dt = k! - e^{-1} sum_{i<=k} k!/i!   -> (const, e^-1, E)
    return (Fr(factorial(k)), Fr(-sum(factorial(k)//factorial(i) for i in range(k+1))), Fr(0))
Jc = {}
def J(k):  # int_0^1 e^{-t} t^k log t ;  J_0 = E(-1); J_k = I_{k-1} + k J_{k-1}
    if k in Jc: return Jc[k]
    if k == 0: r = (Fr(0), Fr(0), Fr(1))   # J_0(z) = -E(z)/z, so J_0(-1) = E(-1)
    else:
        a = I(k-1); b = J(k-1); r = tuple(a[i] + k*b[i] for i in range(3))
    Jc[k] = r; return r
def dbl(k, j):  # int int e^{-uv} u^k v^j
    if k == j: return tuple(-x for x in J(k))
    a, b = I(k), I(j)
    return tuple((a[i]-b[i])/(j-k) for i in range(3))
def form(n):
    p = [(-1)**j*comb(n, j)*comb(n+j, n) for j in range(n+1)]
    q = [(-1)**k*comb(n, k)*comb(2*n+k, n) for k in range(n+1)]
    tot = [Fr(0)]*3
    for k in range(n+1):
        for j in range(n+1):
            d = dbl(k, j)
            for i in range(3): tot[i] += q[k]*p[j]*d[i]
    s = (-1)**(n+1)
    return tuple(s*x for x in tot)
def value(f): return f[0] + f[1]*EM1 + f[2]*E1
if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    for n in range(1, N+1):
        f = form(n)
        dn = 1
        for i in range(1, n+1): dn = lcm(dn, i)
        den = lcm(*[x.denominator for x in f])
        H = max(abs(x) for x in f)
        v = value(f)
        print(n, "den|d_n:", dn % den == 0, "den=", den,
              "log H/log n! = %.3f" % (float(mp.log(H))/log(factorial(n))) if n > 1 else "",
              "log|L|/log n! = %.3f" % (float(mp.log(abs(v)))/log(factorial(n))) if n > 1 else "",
              "|L| n!^2/(16/81)^n = %.3e" % float(abs(v)*mp.factorial(n)**2/(mp.mpf(16)/81)**n))
