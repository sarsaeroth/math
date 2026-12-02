# Recompute the omega=2 increments n=8..299 with exact integer arithmetic (min over residues of exact subset sums).
from math import prod
from fractions import Fraction
from sympy import primerange
ps=list(primerange(2,5000))
total=Fraction(0)
for n in range(8,300):
    p=ps[n+2]; base=ps[:n+2]; Pm=prod(base)
    vals=[Pm//q for q in base]
    best={0:0}
    for v in vals:
        nb=dict(best)
        for r,s in best.items():
            t=(r+v)%p; ns=s+v
            if t not in nb or ns<nb[t]: nb[t]=ns
        best=nb
    assert len(best)==p
    total+=Fraction(max(best.values()), Pm*p)
print("exact increments n=8..299 =", float(total))
