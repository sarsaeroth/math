# Assemble the threshold  ell_inf = gamma_G + sum_{p in (23,X1]} min(c_p, w_p) + sum_{p>X1} u_p.
#   c_p : exact pool cost (omega2_small_pools_X1.pkl, recomputed here as Fractions)
#   w_p : window bound (1/p) sum_{s in window} 1/s for the BEG alternative (only used for p > 2000,
#         where the window of largest primes below p never reaches V0)
#   primes p > X1: window/EH sums read from the run logs given on the command line.
# usage: python3 omega2_small_threshold.py X1 logfile...
import sys, re, math, pickle
from math import prod
from fractions import Fraction
from sympy import primerange

X1=int(sys.argv[1])
D=pickle.load(open(f"omega2_small_pools_{X1}.pkl","rb"))
PS=list(primerange(2,X1+1)); pos={p:i for i,p in enumerate(PS)}
RES={}
for q,lst in D['chosen'].items():
    for h,W in lst: RES[h]={q,*W}

def window(p):
    i=pos[p]; mask=(1<<p)-1; S=1; acc=[]; j=i-1
    while S!=mask:
        s=PS[j]; r=pow(s,-1,p)
        S|=((S<<r)|(S>>(p-r)))&mask; acc.append(1.0/s); j-=1
    assert PS[j+1]>23
    return math.fsum(acc)/p

pool_sum=0.0; mixed=0.0; nwin=0
for p,lst in sorted(D['chosen'].items()):
    cp=float(sum(Fraction((prod(W)+p*sum(prod(W)//u for u in W))//h, p*prod(W)) for h,W in lst))*(1+1e-12)
    pool_sum+=cp
    if p>2000:
        wp=window(p)*(1+1e-9)
        if wp<cp: nwin+=1
        mixed+=min(cp,wp)
    else: mixed+=cp
gammaG=263/prod(primerange(2,24))
print(f"gamma_G = {gammaG:.6e}")
print(f"primes in (23,{X1}]: pools only {pool_sum:.6e};  per-prime min(pool, window) {mixed:.6e}  ({nwin} primes use the window)")
tail=0.0
for f in sys.argv[2:]:
    txt=open(f).read()
    m=re.search(r"sum u_p <= ([0-9.e+-]+)",txt) or re.search(r"total <= ([0-9.e+-]+)",txt)
    print(f"  {f}: {float(m.group(1)):.6e}"); tail+=float(m.group(1))
print(f"ell_inf <= {gammaG+mixed+tail:.6e}")
