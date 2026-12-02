# Checks for directions/16_fable_open_threads.md.  Small, exact where possible.  Run: python3 checks16.py
import sympy as sp
from math import factorial, comb
from fractions import Fraction
import mpmath as mp
mp.mp.dps = 40
x, s = sp.symbols('x s', positive=True)

print("C1: test functions of Theorem A (c=2); exact moments via int x^m e^{-2x} = m!/2^(m+1),")
print("    int x^m log x e^{-2x} = m!(H_m - g)/2^(m+1) with g = gamma + log 2 kept symbolic")
g = sp.Symbol('g')
def mom(h, k, withlog):
    P = sp.Poly(sp.expand(h*sp.exp(2*x)), x)
    tot = 0
    for (j,), cf in P.terms():
        m = j + k
        val = sp.Rational(factorial(m), 2**(m+1))
        if withlog: val *= (sp.harmonic(m) - g)
        tot += cf*val
    return sp.expand(tot)
for N in (1, 2, 3, 4, 6, 9):
    phi = sp.exp(-2*x)
    h0 = sp.diff(x**N*sp.diff(x**N*phi, x, N), x, N)
    h1 = sp.diff(x**N*sp.diff(x**(N+1)*phi, x, N), x, N)
    ht = 2*h1 - (N+1)*h0
    ok = all(mom(h, k, w) == 0 for k in range(N) for h in (h0, ht) for w in (False, True))
    top0 = mom(h0, N, False) - sp.Rational(factorial(N)**3, 2**(N+1))
    topt = mom(ht, N, False)
    toptl = mom(ht, N, True) - sp.Rational(factorial(N)**3, 2**(N+1))
    f0 = sp.lambdify(x, h0*sp.exp(x), 'mpmath'); ft = sp.lambdify(x, ht*sp.exp(x), 'mpmath')
    grid = [mp.mpf(i)/20 for i in range(0, 20*120)]
    sup0 = max(abs(f0(t)) for t in grid); supt = max(abs(ft(t)) for t in grid)
    print(f"  N={N}: vanishing {ok}; top0-diff {top0}; <x^N,ht>={topt}; <x^N log x,ht>-diff {toptl};"
          f" sup|h0 e^x|/(N!^2 36^N)={mp.nstr(sup0/(factorial(N)**2*36**N),5)};"
          f" sup|ht e^x|/(5(N+1)N!^2 36^N)={mp.nstr(supt/(5*(N+1)*factorial(N)**2*36**N),5)}")

print("C2: threshold N0 = least N with N!/(10(N+1)72^N) > 1 for all larger N")
N0 = None
for N in range(1, 400):
    if Fraction(factorial(N), 10*(N+1)*72**N) > 1:
        N0 = N; break
print("  first N with bound > 1:", N0, " (bound increasing from N=72 on)")

print("C3: Fact 1, B_n W - A_n = n! sum_{k>=n} (-1)^(k+n) C(k,n) k!  (mod (M+1)!), and (n!)^2-divisibility")
M = 40
S = sum((-1)**k*factorial(k) for k in range(M+1))
B = [1, 2]; A = [0, 1]
for n in range(2, 13):
    B.append(2*n*B[-1] - (n-1)**2*B[-2]); A.append(2*n*A[-1] - (n-1)**2*A[-2])
ok = True
for n in range(0, 12):
    lhs = B[n]*S - A[n]
    rhs = factorial(n)*sum((-1)**(k+n)*comb(k, n)*factorial(k) for k in range(n, M+1))
    ok &= ((lhs - rhs) % factorial(M+1-n) == 0) and (lhs % factorial(n)**2 == 0)
    ok &= (B[n] == sum(comb(n, k)*factorial(n)//factorial(k) for k in range(n+1)))
    if n < 11: ok &= (B[n]*A[n+1] - B[n+1]*A[n] == factorial(n)**2)
print("  all n<12:", ok)

print("C4: Hankel determinants of e^{-t}/(1+t) dt are linear in delta = superfactorial^2 * Pade form")
d = sp.Symbol('d')
def Sm(m): return sum((-1)**k*factorial(k) for k in range(m+1))
u = lambda m: (-1)**m*(d - Sm(m-1))
ok = True
for n in range(1, 7):
    H = sp.expand(sp.Matrix(n, n, lambda i, j: u(i+j)).det())
    sf = 1
    for k in range(n-1): sf *= factorial(k)**2
    ok &= sp.expand(H - sf*(B[n-1]*d - A[n-1])) == 0 or sp.expand(H + sf*(B[n-1]*d - A[n-1])) == 0
print("  n<=6:", ok)

print("C5: n! * int e^-t t^n/(1+t)^(n+1) dt = B_n delta - A_n")
delta = mp.e*mp.e1(1)
for n in range(0, 7):
    I = mp.quad(lambda t: mp.e**(-t)*t**n/(1+t)**(n+1), [0, 1, 10, 60, mp.inf])
    print(f"  n={n}: {mp.nstr(factorial(n)*I,15)}  {mp.nstr(B[n]*delta-A[n],15)}")

print("C6: x log x - x + 1 >= 0 has integral 1 - gamma:",
      mp.nstr(mp.quad(lambda t: (t*mp.log(t)-t+1)*mp.e**(-t), [0, 1, 50, mp.inf]), 15), mp.nstr(1-mp.euler, 15))

print("C7: delta-analogue, sup_t |D^N[t^N e^{-4t}]| (1+t) e^t / (N! 3^N) <= 1")
for N in (2, 4, 6):
    g = sp.lambdify(x, sp.diff(x**N*sp.exp(-4*x), x, N)*(1+x)*sp.exp(x), 'mpmath')
    print("  N=%d: %s" % (N, mp.nstr(max(abs(g(mp.mpf(i)/100)) for i in range(0, 3000))/(factorial(N)*3**N), 5)))
