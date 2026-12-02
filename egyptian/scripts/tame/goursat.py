import sys, io; _o=sys.stdout; sys.stdout=io.StringIO()
from tame_structure import subgroup
sys.stdout=_o
from coincide import ordm
from math import gcd, lcm
from collections import defaultdict
from sympy import factorint, totient
bad=tot=0; maxmult=(0,None)
for e in range(3,4000,2):
    units=[r for r in range(1,e) if gcd(r,e)==1]
    subs={}
    for r in units: subs.setdefault(subgroup(r,e),r)
    groups=defaultdict(list)
    fac=factorint(e)
    for H,r in subs.items():
        comp=tuple(ordm(r,q**a) for q,a in sorted(fac.items()))
        groups[comp].append(r)
    for comp,rs in groups.items():
        pred=1
        for o in comp: pred*=totient(o)
        pred//= totient(lcm(*comp))
        tot+=1
        if pred!=len(rs): bad+=1
        if len(rs)>maxmult[0]: maxmult=(len(rs),(e,comp))
print("odd e<4000: component-order classes",tot,"count-formula failures",bad,"max multiplicity",maxmult)
