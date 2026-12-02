import sys, io; _o=sys.stdout; sys.stdout=io.StringIO()
from tame_structure import tame_r, subgroup
sys.stdout=_o
from coincide import ordm
from math import gcd
from collections import defaultdict
from sympy import divisors, factorint
def reduce_(e,r):
    # strip prime-power factors q^a || e with r == 1 mod q^a (they split off as a central direct factor)
    e1=1
    for q,a in factorint(e).items():
        if (r-1)%(q**a)==0: e1*=q**a
    return e//e1, e1
N=int(sys.argv[1]); byF=defaultdict(set); byK=defaultdict(set)
for e in range(1,N+1):
    units=[r for r in range(1,e+1) if gcd(r,e)==1] if e>1 else [1]
    subs={}
    for r in units: subs.setdefault(subgroup(r,e),r)
    for H,r in subs.items():
        d=len(H); m=1
        while e*d*m<=N:
            F=tame_r(r,e,d*m)
            er,e1=reduce_(e,r)
            prof=tuple(ordm(r,t) for t in divisors(er))
            K=(er,d,prof,e1*m)     # T(e_red,r) (x) U_{e1*m}
            byF[F].add(K); byK[K].add(F); m+=1
print("fractions",len(byF),"canonical keys",len(byK),
      "| key->>1 frac:",sum(len(v)>1 for v in byK.values()),
      "| frac->>1 key:",sum(len(v)>1 for v in byF.values()))
for F,v in byF.items():
    if len(v)>1: print("  ",max(F),sorted(v)[:4])
