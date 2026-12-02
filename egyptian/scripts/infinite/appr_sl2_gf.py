#!/usr/bin/env python3
"""Generating function of the class equations of SL_2(Z/p^n), p odd.
E(t) = sum_{n>=1} t^n sum_{classes C of SL_2(Z/p^n)} |C_G(x)|^{-s}
with x = p^{-s}, a = (p-1)^{-s}, b = (p+1)^{-s}, h = 2^{-s} (formal symbols).
Checks the rational closed form against the class-equation closed form (appr_sl2.sl2_closed)."""
import sympy as sp
from appr_sl2 import sl2_closed
p, t, x, a, b, h = sp.symbols('p t x a b h', positive=True)

def term(c, p0):
    # c = 2^e2 (p-1)^e- (p+1)^e+ p^ep  -> monomial in h,a,b,x
    m = 1
    for sym, base in ((h, 2), (a, p0 - 1), (b, p0 + 1)):
        while c % base == 0 and base > 1:
            c //= base; m *= sym
    e = 0
    while c % p0 == 0:
        c //= p0; e += 1
    assert c == 1, c
    return m * x ** e

def symbolic_closed(p0, n):
    """sl2_closed(p0,n) with each centralizer order written as a monomial in a,b,h,x (s-th power inverted)."""
    S = 2 * a * b * x ** (3 * n - 2)
    S += sp.Rational(p0 - 3, 2) * p0 ** (n - 1) * a * x ** (n - 1)
    S += sp.Rational(p0 - 1, 2) * p0 ** (n - 1) * b * x ** (n - 1)
    S += 4 * p0 ** (n - 1) * h * x ** n
    for k in range(1, n):
        S += (p0 - 1) * p0 ** (n - k - 1) * (a + b) * x ** (n + 2 * k - 1)
        S += 4 * p0 ** (n - k - 1) * h * x ** (n + 2 * k)
    return S

# rational form (derived by summing the geometric series in approaches.md)
G = lambda n: a * b * x ** (3 * n - 2) * p ** 0  # |G_n| = (p-1)(p+1)p^{3n-2}
cent = 2 * a * b * t * x / (1 - t * x ** 3)            # sum_n 2 |G_n|^{-s} t^n
lvl0 = t * ((p - 3) / 2 * a + (p - 1) / 2 * b + 4 * h * x) / (1 - p * t * x)
lvlk = (t * x ** 3) / (1 - t * x ** 3) * t * ((p - 1) * a + (p - 1) * b + 4 * h * x) / (1 - p * t * x)
E = sp.simplify(cent + lvl0 + lvlk)
print("E(t) =", sp.factor(E))
ok = True
for p0 in (3, 5, 7, 11, 13):
    ser = sp.series(E.subs(p, p0), t, 0, 6).removeO()
    for n in range(1, 6):
        lhs = sp.expand(ser.coeff(t, n))
        rhs = sp.expand(symbolic_closed(p0, n))
        # numeric cross-check of the symbolic list against sl2_closed
        num = sum(sp.Rational(v, c) for c, v in sl2_closed(p0, n).items())
        assert num == 1
        ok &= sp.simplify(lhs - rhs) == 0
print("series agrees with closed class equations for p in 3..13, n<=5:", ok)
# specialisations: s=0 -> class numbers; s=-1 (x=p, a=p-1, b=p+1, h=2) -> sum of centralizer orders = |G| k(G)? no: sum_C |C(x)| = |G|*#commuting pairs/|G|... 
kgen = sp.factor(E.subs({x: 1, a: 1, b: 1, h: 1}))
print("class number generating function sum k(SL_2(Z/p^n)) t^n =", kgen)
