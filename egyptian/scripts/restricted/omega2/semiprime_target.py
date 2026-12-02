import sys, time
from fractions import Fraction
from itertools import combinations
from sympy import primerange
PMAX=int(sys.argv[1]); LIMIT=int(sys.argv[2]); SMAX=int(sys.argv[3]); TL=float(sys.argv[4]); TARGET=Fraction(sys.argv[5])
ps=list(primerange(2,PMAX+1))
# subsets of primes below r with residue of sum of inverses mod r
subsets={}
for i,r in enumerate(ps):
    lower=ps[:i]; table={}
    for s in range(0,SMAX+1):
        for Q in combinations(lower,s):
            res=sum(pow(q,-1,r) for q in Q)%r
            table.setdefault(res,[]).append(Q)
    for res in table: table[res].sort(key=lambda Q:(len(Q),-sum(Fraction(1,q) for q in Q)))
    subsets[r]=table
# remaining-term reciprocals for primes up to index i (pairs with larger prime <= ps[i])
recips={}
for i in range(len(ps)):
    rec=sorted((Fraction(1,ps[a]*ps[b]) for b in range(i+1) for a in range(b)),reverse=True)
    pref=[Fraction(0)]
    for x in rec: pref.append(pref[-1]+x)
    recips[i]=pref
def lb_terms(R,i):
    pref=recips[i]
    if R==0: return 0
    if pref[-1]<R: return 10**9
    lo,hi=0,len(pref)-1
    while lo<hi:
        mid=(lo+hi)//2
        if pref[mid]>=R: hi=mid
        else: lo=mid+1
    return lo
best=[None]; t0=time.time(); nodes=[0]
def rec(i,R,cnt,chosen):
    nodes[0]+=1
    if time.time()-t0>TL: raise TimeoutError
    if R==0:
        if best[0] is None or cnt<len(best[0]):
            best[0]=list(chosen); print("found",cnt,"terms, max den",max(chosen),flush=True); raise TimeoutError
        return
    if i<1: return
    lim=(len(best[0])-1) if best[0] else LIMIT
    if cnt+lb_terms(R,i)>lim: return
    r=ps[i]; num,den=R.numerator,R.denominator
    if den%r==0: X=(num*pow(den//r,-1,r))%r
    else: X=0
    for Q in subsets[r].get(X,[]):
        if cnt+len(Q)>lim: continue
        Rn=R-Fraction(sum(Fraction(1,q) for q in Q),r) if Q else R
        if Rn<0: continue
        rec(i-1,Rn,cnt+len(Q),chosen+[q*r for q in Q])
try: rec(len(ps)-1,TARGET,0,[])
except TimeoutError: print("time limit")
print("best:",len(best[0]) if best[0] else None, sorted(best[0]) if best[0] else "", "nodes",nodes[0])
