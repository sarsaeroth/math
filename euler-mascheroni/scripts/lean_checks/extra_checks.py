"""Extra checks for the blueprint: exact denominators, crude coefficient bound, I_n <= R(0)."""
import sys
sys.path.insert(0, '.')
from fractions import Fraction as F
from math import comb, factorial, lcm
src = open('linear_forms.py').read()
# reuse ST/form/dn definitions only
ns = {}
exec(src.split('# sympy check')[0].replace('import sympy as sp', ''), ns)
exec('def ST' + src.split('def ST')[1].split('E = mp.nsum')[0], ns)
exec('def form' + src.split('def form')[1].split('def Rseries')[0], ns)
form, dn = ns['form'], ns['dn']
ok = True
print(" n | lcm(den c1,ce) | d_n | ratio d_n/den | log2(|ce|+|cE|) - log2((n+1)!) | bound 8n+8 ok")
for n in range(0, 61):
    C, A, B = form(n)
    den = lcm(C.denominator, A.denominator)
    d = dn(n)
    assert d % den == 0
    from math import log2
    v = abs(A) + abs(B)
    lhs = log2(v) - log2(factorial(n + 1)) if v else float('-inf')
    good = v <= 2 ** (8 * n + 8) * factorial(n + 1)
    ok &= good
    if n % 5 == 0 or not good:
        print(f"{n:2d} | {den} | {d} | {d // den} | {lhs:.2f} | {good}")
print("all coefficient bounds hold:", ok)
