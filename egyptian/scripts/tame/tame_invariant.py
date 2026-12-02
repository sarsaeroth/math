import sys, io; _o=sys.stdout; sys.stdout=io.StringIO()
from tame_structure import tame_r, subgroup
sys.stdout=_o
from math import gcd
from collections import defaultdict
N=2000
byfrac=defaultdict(set); bykey=defaultdict(set)
for e in range(1,N+1):
    units=[r for r in range(1,e+1) if gcd(r,e)==1] if e>1 else [1]
    subs={}
    for r in units: subs.setdefault(subgroup(r,e),r)
    for H,r in subs.items():
        d=len(H); m=1
        while e*d*m<=N:
            F=tame_r(r,e,d*m)
            eb=e//gcd(e,r-1) if e>1 else 1          # |G'|
            Hb=tuple(sorted(subgroup(r,eb))) if eb>1 else (0,)
            key=(e*d*m, eb, Hb, d)                   # (order, |G'|, action on G', |G/I| part acting)
            byfrac[F].add(key); bykey[key].add(F); m+=1
print("fractions:",len(byfrac),"keys:",len(bykey))
print("keys giving >1 fraction:",sum(len(v)>1 for v in bykey.values()))
print("fractions with >1 key:",sum(len(v)>1 for v in byfrac.values()))
ex=[(F,v) for F,v in byfrac.items() if len(v)>1][:5]
for F,v in ex: print(max(F),len(F),sorted(v))
from sympy import factorint
from collections import Counter
exc=[(max(F),sorted(v)) for F,v in byfrac.items() if len(v)>1]
print("exception orders:",sorted(set(n for n,_ in exc))[:40])
print("|G'| in exceptions:",Counter(k[1] for n,v in exc for k in v))
print("all exceptions have |G'| a prime power with d divisible by that prime?",
      all(len(factorint(k[1]))==1 for n,v in exc for k in v))
