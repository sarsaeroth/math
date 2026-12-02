# Exact block of L_10(8) (omega=2): subset sums of P_10/(p_i p_j), using a Python big-int bitset (~6e9 bits).
from itertools import combinations
from math import prod
from sympy import primerange
import time
ps=list(primerange(2,100))[:10]; P=prod(ps)
items=sorted(P//(a*b) for a,b in combinations(ps,2)); sig=sum(items)
t=time.time(); B=1
for x in items: B|=B<<x
print("built",time.time()-t, flush=True)
# find largest zero below sig//2: check bits from mid downwards in chunks
mid=sig//2
chunk=1<<24
pos=mid
while pos>0:
    lo=max(0,pos-chunk)
    seg=(B>>lo)&((1<<(pos-lo))-1)
    full=(1<<(pos-lo))-1
    if seg!=full:
        inv=full^seg
        z=lo+inv.bit_length()-1
        print(f"omega=2 n=8: sigma={sig}, block starts at {z+1}, lo/sigma={(z+1)/sig:.5f}, normalized={(z+1)/P:.5f}", flush=True)
        break
    pos=lo
