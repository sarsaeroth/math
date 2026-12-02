# Independent re-check of the certificates used for the omega=2 threshold below 0.1464.
#  (1) G (V0 = primes <= 23, one star per centre >= 29) is gap-free on [263, sigma_G - 263] / P_V0:
#      recomputed with the items in the reverse order.
#  (2) pools (omega2_small_pools_X1.pkl): every p-star is valid (h prime, h | P_W + p N_W, h > X1,
#      h not in V0, h not a G centre), centres are globally distinct, the chosen stars' h^{-1}
#      cover Z/p by subset sums, and sum of c_p is recomputed exactly.
# usage: python3 omega2_small_verify.py X1
import sys
from math import prod
from fractions import Fraction
from itertools import combinations
from sympy import primerange, isprime
from omega2_small_stars import stars

X1=int(sys.argv[1])
V0=list(primerange(2,24)); P=prod(V0)
ST=stars(V0,29)
for s,r,U in ST:
    PU=prod(U); NU=sum(PU//u for u in U)
    assert isprime(r) and r not in V0 and NU%r==0 and s*PU==(NU//r)*P
items=[P//(a*b) for a,b in combinations(V0,2)]+[s for s,_,_ in ST]
sig=sum(items); B=1
for x in sorted(items,reverse=True): B|=B<<x
lo,hi=263,sig-263
seg=(B>>lo)&((1<<(hi-lo+1))-1)
assert seg==(1<<(hi-lo+1))-1 and not (B>>262)&1
print(f"(1) G ok: {len(ST)} stars, sigma_G/P={sig/P:.6f}, gap-free on [263, sigma-263], 262 missing; gamma_G=263/P={263/P:.4e}")

import pickle
D=pickle.load(open(f"omega2_small_pools_{X1}.pkl","rb"))
gc={r for _,r,_ in ST}; seen=set(); total=Fraction(0)
for p,lst in D['chosen'].items():
    mask=(1<<p)-1; S=1; cp=Fraction(0)
    for h,W in lst:
        PW=prod(W); n=PW+p*sum(PW//u for u in W)
        assert isprime(h) and h>X1 and h not in gc and h not in seen and n%h==0 and set(W)<=set(V0)
        seen.add(h); r=pow(h,-1,p)
        S|=((S<<r)|(S>>(p-r)))&mask
        cp+=Fraction(n//h,p*PW)
    assert S==mask, p
    total+=cp
assert sorted(D['chosen'])==list(primerange(24,X1+1))
print(f"(2) pools ok for all {len(D['chosen'])} primes in (23,{X1}]: sum c_p = {float(total):.6e} (exact), {len(seen)} distinct centres")
