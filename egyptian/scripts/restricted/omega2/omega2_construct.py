# Constructive omega=2 induction: m = sum of distinct 1/(p q).
import sys
from fractions import Fraction
from math import prod
from itertools import combinations
from sympy import primerange
m=int(sys.argv[1])
allp=list(primerange(2,10**6))
# choose N with e2(N) >= m + 0.21
e1=e2=0.0; N=0
for p in allp:
    e2+=e1/p; e1+=1/p; N+=1
    if e2>=m+0.21 and N>=10: break
ps=allp[:N]; print("m=",m,"N=",N,"p_N=",ps[-1], flush=True)
def minrep(level_ps, p, r, want_max):
    # elements: a_i = P_{M-1}/q for q in level_ps (P_{M-1}=prod(level_ps)); need subset with sum = r mod p, min (or max) exact sum
    Pm=prod(level_ps)
    vals=[Pm//q for q in level_ps]
    if want_max: r=(sum(vals)-r)%p      # max subset with residue r = complement of min subset with residue (total - r)
    INF=None
    best={0:(0,())}                       # residue -> (sum, tuple of indices)
    for idx,v in enumerate(vals):
        nb=dict(best)
        for res,(s,S) in best.items():
            t=(res+v)%p; ns=s+v
            if t not in nb or ns<nb[t][0]: nb[t]=(ns,S+(idx,))
        best=nb
    s,S=best[r]
    if want_max:
        S=tuple(i for i in range(len(vals)) if i not in S); s=sum(vals)-s
    return s,[level_ps[i] for i in S]
pairs=[]
T=m*prod(ps); M=N
while M>9:
    p=ps[M-1]; lower=ps[:M-1]
    sig=sum(prod(ps[:M])//(a*b) for a,b in combinations(ps[:M],2))
    want_max = T > sig//2
    a,chosen=minrep(lower,p,T%p,want_max)
    assert (T-a)%p==0
    pairs+=[(q,p) for q in chosen]
    T=(T-a)//p; M-=1
# base: 9 primes, items P_9/(a b), meet in the middle
base=ps[:9]; P9=prod(base)
its=[(P9//(a*b),(a,b)) for a,b in combinations(base,2)]
h=len(its)//2; L1,L2=its[:h],its[h:]
def allsums(L):
    out={0:()}
    for v,pr in L:
        new={}
        for s,S in out.items():
            new.setdefault(s+v,S+(pr,))
        for s,S in new.items(): out.setdefault(s,S)
    return out
S1=allsums(L1); S2=allsums(L2)
found=None
for s,S in S1.items():
    if T-s in S2: found=S+S2[T-s]; break
assert found is not None, "base target not representable"
pairs+=list(found)
dens=[a*b for a,b in pairs]
assert len(set(dens))==len(dens)
tot=sum(Fraction(1,d) for d in dens)
print("terms:",len(dens)," max denominator:",max(dens)," sum ==",tot, " correct:", tot==m)
open(f"two_as_semiprimes_m{m}.txt","w").write("\n".join(map(str,sorted(dens))))
