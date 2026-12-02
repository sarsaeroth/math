import sys, io; _o=sys.stdout; sys.stdout=io.StringIO()
from tame_structure import tame_r, subgroup
sys.stdout=_o
from coincide import ordm
from math import gcd
from collections import defaultdict
from sympy import factorint
# For odd e: does N_q := #elements with class size prime to q (readable from fraction) determine o_q = ord_{q^a}(r)?
table=defaultdict(set); fails=0
for e in range(3,2001,2):
    units=[r for r in range(1,e) if gcd(r,e)==1]
    subs={}
    for r in units: subs.setdefault(subgroup(r,e),r)
    fac=factorint(e)
    for H,r in subs.items():
        d=len(H)
        if e*d>6000: continue
        F=tame_r(r,e,d); n=e*d
        for q,a in fac.items():
            Nq=sum(n//c for c in F if (n//c)%q)   # elements whose class size is prime to q
            table[(e,d,q,Nq)].add(ordm(r,q**a))
amb=[(k,v) for k,v in table.items() if len(v)>1]
print("(e,d,q,N_q) keys:",len(table)," ambiguous:",len(amb))
for k,v in amb[:8]: print("  e,d,q,N_q=",k," o_q in",v)
# among ambiguous: does q divide d always?
print("all ambiguous have q | d:", all(k[1]%k[2]==0 for k,_ in amb))
