import sys, io; _o=sys.stdout; sys.stdout=io.StringIO()
from tame_structure import subgroup, orbits
sys.stdout=sys.__stdout__
from coincide import ordm
from math import gcd
from collections import Counter, defaultdict
from sympy import divisors
def terms(r,e,d):
    out=[]  # (coset i, denominator)
    for i in range(d):
        g=e if i==0 else gcd(r**i-1,e)
        for o in orbits(r%g if g>1 else 0,g): out.append((i,d*g//o))
    return out
a_fail=0; a_tot=0
byN=defaultdict(set)
for e in range(3,1501):
    units=[r for r in range(1,e) if gcd(r,e)==1]
    subs={}
    for r in units: subs.setdefault(subgroup(r,e),r)
    for H,r in subs.items():
        d=len(H)
        if e*d>8000: continue
        T=terms(r,e,d); a_tot+=1
        inert=sorted(D for i,D in T if i==0); divis=sorted(D for i,D in T if D%e==0)
        if inert!=divis: a_fail+=1
        N=tuple(sorted(Counter(o for o in orbits(r%e,e)).items()))   # orbit sizes on Z/e (with multiplicity)
        prof=tuple(ordm(r,t) for t in divisors(e))
        byN[(e,d,N)].add(prof)
print("(a) inertia terms == terms with e | denominator:",a_tot-a_fail,"/",a_tot)
amb=[(k,v) for k,v in byN.items() if len(v)>1]
print("(b) orbit-size distribution on Z/e determines profile? ambiguous:",len(amb),"of",len(byN))
for k,v in amb[:3]: print("   ",k[:2],v)
