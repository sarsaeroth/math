import sys, io; _o=sys.stdout; sys.stdout=io.StringIO()
from tame_structure import tame_r, subgroup
sys.stdout=_o
from coincide import ordm
from math import gcd
from collections import defaultdict
from sympy import divisors, factorint
N=int(sys.argv[1])
# (a) fixed e, fixed f: fraction <-> profile on Div(e)?
viol=0; samep_diffsub=0; cases=0
cross=defaultdict(set)
for e in range(2,N+1):
    units=[r for r in range(1,e+1) if gcd(r,e)==1]
    subs={}
    for r in units: subs.setdefault(subgroup(r,e),r)
    byd=defaultdict(list)
    for H,r in subs.items(): byd[len(H)].append(r)
    for d,rs in byd.items():
        if e*d>N: continue
        prof={r:tuple(ordm(r,t) for t in divisors(e)) for r in rs}
        frac={r:tame_r(r,e,d) for r in rs}
        for a in rs:
            for b in rs:
                if a<b:
                    cases+=1
                    if (prof[a]==prof[b])!=(frac[a]==frac[b]): viol+=1
                    if prof[a]==prof[b]: samep_diffsub+=1
        for r in rs: cross[frac[r]].add((e,d))
print("pairs (same e,d):",cases," profile<->fraction violations:",viol," same-profile distinct-subgroup pairs:",samep_diffsub)
multi=[(F,v) for F,v in cross.items() if len(v)>1]
print("fractions (f=d, nonabelian etc) arising from >1 (e,d):",len(multi))
for F,v in multi[:6]: print("  |G|=",max(F),sorted(v))
