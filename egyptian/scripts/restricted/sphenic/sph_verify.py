# sph_verify.py FILE -- exact check: distinct, each term squarefree with exactly 3 prime factors, sum of 1/n == 1.
import sys
from fractions import Fraction
from sympy import factorint
xs = [int(l) for l in open(sys.argv[1]) if l.strip()]
assert len(set(xs)) == len(xs), "not distinct"
for x in xs:
    f = factorint(x); assert len(f) == 3 and all(e == 1 for e in f.values()), x
s = sum(Fraction(1, x) for x in xs)
print(sys.argv[1], "terms", len(xs), "distinct sphenic: ok", "sum == 1:", s == 1)
