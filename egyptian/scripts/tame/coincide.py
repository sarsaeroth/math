# Conjecture: tame fraction  <=>  key2 = (|G|, d, e' = |G'|, order profile t -> ord_t(r) on divisors t of e').
import sys, io; _o=sys.stdout; sys.stdout=io.StringIO()
from tame_structure import tame_r, subgroup
sys.stdout=_o
from math import gcd
from collections import defaultdict
from sympy import divisors
def ordm(r,t):
    if t==1: return 1
    x=r%t; k=1
    while x!=1: x=x*r%t; k+=1
    return k
if __name__=="__main__":
    N=int(sys.argv[1]) if len(sys.argv)>1 else 3000
    byF=defaultdict(set); byK=defaultdict(set)
    for e in range(1,N+1):
        units=[r for r in range(1,e+1) if gcd(r,e)==1] if e>1 else [1]
        subs={}
        for r in units: subs.setdefault(subgroup(r,e),r)
        for H,r in subs.items():
            d=len(H); m=1
            while e*d*m<=N:
                F=tame_r(r,e,d*m)
                ep=e//gcd(e,r-1) if e>1 else 1
                prof=tuple(ordm(r,t) for t in divisors(ep))
                K=(e*d*m,d,ep,prof)
                byF[F].add(K); byK[K].add(F); m+=1
    print("N=",N,"fractions",len(byF),"keys",len(byK))
    print("key -> >1 fraction:",sum(len(v)>1 for v in byK.values()))
    print("fraction -> >1 key:",sum(len(v)>1 for v in byF.values()))
    for F,v in list(byF.items()):
        if len(v)>1: print("  e.g.",sorted(v)[:3]); break
    