"""Predicted deg x(tau)/h(D), tau=i sqrt(r)/2, from 5-isogeny volcano structure (see directions/G2)."""
import json
from fractions import Fraction as Fr
from math import gcd
def disc(r):
    a,b=r.numerator,r.denominator
    A,C=4*b,a; g=gcd(A,C); return -4*(A//g)*(C//g)
def kron5(D):
    m=D%5; return 0 if m==0 else (1 if m in (1,4) else -1)
def nunits(D): return {-3:6,-4:4}.get(D,2)
def pred(r):
    D=disc(r); D5=disc(25*r)
    if D5==25*D:                     # descending: 5 - (D/5) subgroups up to Aut(E)/{+-1}
        return Fr(5-kron5(D), nunits(D)//2)
    return Fr(1)                       # horizontal (5 ramified) or ascending: unique such subgroup
t=json.load(open('table_1_16o15.json')); bad=[]; from collections import Counter; cnt=Counter()
for e in t:
    r=Fr(e['r']); assert disc(r)==e['D'], (r,disc(r),e['D'])
    p=pred(r); obs=Fr(e['deg_x'],e['h']); cnt[(p,obs==p)]+=1
    if p!=obs: bad.append((str(r),e['D'],e['h'],e['deg_x'],p))
print(cnt); print('mismatches',bad)
