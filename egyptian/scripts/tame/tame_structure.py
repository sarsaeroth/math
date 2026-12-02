from tame_formula import tame, ordmod, orbits
from math import gcd
from collections import Counter, defaultdict
def tensorU(cs,m): return sorted(c*m for c in cs for _ in range(m))
# (1) F(e, d*m) == F(e,d) (x) U_m
bad=0
for p in [2,3,5,7,11]:
    for e in range(1,60):
        if e%p==0: continue
        d=ordmod(p,e)
        for m in [2,3,4,6]:
            if tame(p,e,d*m)!=tensorU(tame(p,e,d),m): bad+=1
print("tensor-with-U_m identity failures:",bad)
# (2) |Z| and k formulas
def nirr(p,g): return len(orbits(p%g if g>1 else 0,g))
bad=0
for p in [2,3,5,7]:
    for e in range(1,80):
        if e%p: 
            d=ordmod(p,e); cs=tame(p,e,d); n=e*d
            if cs.count(n)!=gcd(e,p-1): bad+=1
            if len(cs)!=sum(nirr(p,gcd(p**i-1,e)) for i in range(1,d+1)): bad+=1
print("|Z| / k formula failures:",bad)
# (3) collisions: does the fraction determine (e, <p mod e>, m)?  Range over all r (any prime p via Dirichlet).
def tame_r(r,e,f):
    cs=[]
    for i in range(f):
        g=gcd(r**i-1,e) if i else e
        for o in orbits(r%g if g>1 else 0,g): cs.append(f*g//o)
    return tuple(sorted(cs))
def subgroup(r,e):
    s={1%e}; x=r%e
    while x not in s: s.add(x); x=x*r%e
    return frozenset(s)
N=2000; seen=defaultdict(set)
for e in range(1,N+1):
    units=[r for r in range(1,e+1) if gcd(r,e)==1] if e>1 else [1]
    subs={}
    for r in units: subs.setdefault(subgroup(r,e),r)
    for H,r in subs.items():
        d=len(H)
        m=1
        while e*d*m<=N:
            seen[tame_r(r,e,d*m)].add((e,tuple(sorted(H))[:6],len(H),m)); m+=1
coll=[(k,v) for k,v in seen.items() if len(v)>1]
print("distinct tame fractions |G|<=%d:"%N,len(seen),"  fractions with >1 parameter set:",len(coll))
for k,v in sorted(coll,key=lambda kv:max(kv[0]))[:12]:
    print("  n=",max(k),"k=",len(k),sorted(v))
