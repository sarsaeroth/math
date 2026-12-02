# Exact block start of L_11(9) = A + 31*L_10(8), via shifted unions of the L_10(8) bitset per residue class mod 31.
from itertools import combinations
from math import prod
from sympy import primerange
import time
ps=list(primerange(2,100))[:11]; p=ps[10]            # p = 31
P10=prod(ps[:10]); P11=P10*p
items=sorted(P10//(a*b) for a,b in combinations(ps[:10],2)); sig10=sum(items)
B=1
for x in items: B|=B<<x
Avals=[P10//q for q in ps[:10]]
A=[0]
for v in Avals: A=A+[a+v for a in A]
sigA=sum(Avals); sig11=sigA+p*sig10; mid11=sig11//2
print("built L10", flush=True)
worst=-1
for rho in range(p):
    alphas=sorted(set((a-rho)//p for a in A if a%p==rho))
    U=0
    for al in alphas: U|=B<<al
    # need: all u with 31u+rho <= mid11 and u >= some start are covered; find largest uncovered u below umax
    umax=(mid11-rho)//p
    chunk=1<<24; pos=umax+1; z=None
    while pos>0:
        lo=max(0,pos-chunk); seg=(U>>lo)&((1<<(pos-lo))-1); full=(1<<(pos-lo))-1
        if seg!=full: z=lo+(full^seg).bit_length()-1; break
        pos=lo
    y=p*z+rho if z is not None else -1
    worst=max(worst,y)
start=worst+1
print(f"omega=2 n=9: sigma={sig11}, block starts at {start}, lo/sigma={start/sig11:.5f}, normalized={start/P11:.5f}", flush=True)
