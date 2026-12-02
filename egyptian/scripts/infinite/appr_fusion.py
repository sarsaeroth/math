#!/usr/bin/env python3
"""Formal codegrees (Ostrik) of some fusion categories with commutative Grothendieck ring,
as Egyptian fractions 1 = sum 1/f_E, tested against the group filters of
class_equation_filters.py (in the research notes, not released) and against group realizability.

Formal codegree of a character chi of K(C): f = sum_{simple X} |chi(X)|^2  (Ostrik, Ex. 2.4);
for Rep(G), chi = evaluation at g, f = |C_G(g)|  -> class equation.

1. Tambara-Yamagami TY(A, chi, tau), |A| = m (exist for every finite abelian A):
   simples a in A (dim 1), M (dim sqrt m);  codegrees 2m, 2m, m^(m-1).
2. Near-group (G, k): characters: psi != 1 on G -> chi(X)=0, f=|G| (|G|-1 times);
   psi = 1 -> chi(X) = d_pm roots of d^2 = |G| + k d, f = |G| + d^2.
   Siehler: categorifiable with k >= 1 only if |G| <= k+1 (and k = |G|-1 iff G = F_q^*).
"""
import sys, math
from fractions import Fraction
from collections import Counter


def filt(s):
    """copy of filt() from class_equation_filters.py (in the research notes, not released) (that module runs code on import)."""
    from sympy import isprime
    n = max(s); c = Counter(s); z = c[n]; others = [x for x in s if x != n]
    if any(n % x for x in s): return "F1 divisor"
    if n % z or any(x % z for x in s): return "F2 center"
    if z == n: return None if len(s) == n else "F5 abelian"
    if not others: return "F5 abelian"
    q = n // z
    if isprime(q): return "F5 G/Z cyclic"
    if any(x == z for x in others): return "F5 C(x)>Z"
    if n % 2 == 1 and any(v % 2 for x, v in Counter(others).items()): return "F3 odd-pairing"
    return None

def ty(m):
    return tuple(sorted([2 * m, 2 * m] + [m] * (m - 1)))

def near_group(g, k):
    disc = k * k + 4 * g
    r = math.isqrt(disc)
    if r * r != disc:
        return None          # irrational codegrees
    dp, dm = (k + r) // 2, (k - r) // 2
    return tuple(sorted([g + dp * dp, g + dm * dm] + [g] * (g - 1)))

def hall_ok_2group(s):
    """P. Hall: |G| = 2^(2n+e): k = 3n + 2^e + 3a, a >= 0 integer."""
    N = max(s).bit_length() - 1
    n, e = divmod(N, 2)
    r = len(s) - 3 * n - 2 ** e
    return r >= 0 and r % 3 == 0

if __name__ == '__main__':
    print("TY codegree fractions (2m,2m,m^(m-1)):  m : basic-filter verdict ; group?")
    for m in range(1, 41):
        s = ty(m)
        assert sum(Fraction(1, x) for x in s) == 1
        v = filt(s)
        is_pow2 = m & (m - 1) == 0
        extra = ''
        if v is None and is_pow2:
            extra = ' Hall: ' + ('ok' if hall_ok_2group(s) else 'FAILS')
        realized = (m & (m - 1) == 0) and (m.bit_length() - 1) % 2 == 0   # m = 4^r (Thm TY)
        print(f"  m={m:2d}: {v or 'passes'}{extra} ; realized by a group: {realized}")
    print("near-group (G,k) with rational codegrees, |G|<=12, k<=3|G|:")
    for g in range(1, 13):
        for k in range(1, 3 * g + 1):
            s = near_group(g, k)
            if s is None:
                continue
            ok_div = all(max(s) % x == 0 for x in s)
            print(f"  |G|={g:2d} k={k:2d} codegrees={s} divisibility(Ostrik)={ok_div} "
                  f"Siehler-allowed={g <= k + 1} filter={filt(s)}")
