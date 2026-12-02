import sys, io; _o=sys.stdout; sys.stdout=io.StringIO()
from tame_structure import tame_r, subgroup
sys.stdout=_o
from coincide import ordm
from math import gcd
from fractions import Fraction
from sympy import factorint
from collections import defaultdict
seen=defaultdict(set)
for e in range(3,1201,2):
    units=[r for r in range(1,e) if gcd(r,e)==1]
    subs={}
    for r in units: subs.setdefault(subgroup(r,e),r)
    fac=factorint(e)
    for H,r in subs.items():
        d=len(H)
        if e*d>5000: continue
        F=tame_r(r,e,d); n=e*d
        for q,a in fac.items():
            if d%q: continue
            oq=ordm(r,q**a); Nq=sum(n//c for c in F if (n//c)%q)
            ratio=Fraction(Nq*oq,n)
            # candidate: fraction of C=C_G(Q) whose sigma-part has q-power order dividing that of a Sylow-complement...
            vq_d=0; x=d
            while x%q==0: x//=q; vq_d+=1
            vq_o=0; x=oq
            while x%q==0: x//=q; vq_o+=1
            seen[(q,vq_d,vq_o)].add(ratio)
for k in sorted(seen): print("q,v_q(d),v_q(o_q)=",k," ratios:",sorted(seen[k])[:6])
