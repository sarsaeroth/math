# Explicit representation of a small rational q = a/b (b squarefree) as a sum of distinct 1/(p q').
#
# Method (see README, 2026-12-01 "below 0.1464"):
#  * V0 = primes <= 23.  G = subset sums of {1/(uv): u<v in V0} and one "star" e1(U)/r per centre r
#    (r prime, r | N_U, U subset V0); G is gap-free on [263, sigma-263]/P_V0 (omega2_small_stars.py).
#  * For each prime p | b outside V0, choose p-stars (h,p,W) (h | P_W + p N_W) whose h^{-1} sum to
#    the p-adic class of q, at minimal weight (exact DP mod p).  Subtracting them leaves t' with
#    denominator | P_V0; then t' P_V0 must lie in G (bitset + backtracking).
#  * The result is checked with fractions.Fraction: exact sum, distinct denominators, each = product
#    of two distinct primes.
# usage: python3 omega2_small_target.py a/b [outfile]
import sys
from fractions import Fraction
from math import prod
from itertools import combinations
from sympy import primerange, factorint, isprime
from omega2_small_stars import stars

q=Fraction(sys.argv[1]); b=q.denominator
fb=factorint(b); assert all(e==1 for e in fb.values()), "denominator must be squarefree"
V0=list(primerange(2,24)); P0=prod(V0)
ST=stars(V0,29)                                   # (int weight at scale P0, centre r, U)
gcent={r for _,r,_ in ST}
B=[p for p in fb if p not in V0]
SUBS=[]
for k in range(1,len(V0)+1):
    for W in combinations(V0,k):
        PW=prod(W); SUBS.append((W,PW,sum(PW//u for u in W)))

pairs=[]; t=q; used=set(gcent)|set(V0)|set(fb)
for p in sorted(B):
    c=(t.numerator*pow(t.denominator//p,-1,p))%p        # p*t mod p
    if c==0: continue
    best={}
    for W,PW,NW in SUBS:
        n=PW+p*NW
        for h in factorint(n):
            if h in used: continue
            w=Fraction(n//h,p*PW)
            if h not in best or w<best[h][0]: best[h]=(w,W)
    el=sorted((w,pow(h,-1,p),h,W) for h,(w,W) in best.items())
    if p<=5000:
        el=el[:400]
        # exact DP mod p: dp[r] = (cost, chosen indices)
        dp={0:(Fraction(0),())}
        for i,(w,r,h,W) in enumerate(el):
            nd=dict(dp)
            for s_,(cw,ch) in dp.items():
                u=(s_+r)%p; nw=cw+w
                if u not in nd or nw<nd[u][0]: nd[u]=(nw,ch+(i,))
            dp=nd
        if c not in dp: sys.exit(f"pool for p={p} does not reach class {c}")
        cost,ch=dp[c]
    else:
        # large p: meet in the middle over subsets of size <= 4 (not necessarily cheapest)
        ch=None; one={}
        for i,(w,r,h,W) in enumerate(el): one.setdefault(r,i)
        if c in one: ch=(one[c],)
        if ch is None:
            two={}
            for i in range(len(el)):
                for j in range(i+1,len(el)): two.setdefault((el[i][1]+el[j][1])%p,(i,j))
            for r_,ij in two.items():
                if (c-r_)%p in one and one[(c-r_)%p] not in ij: ch=ij+(one[(c-r_)%p],); break
            if ch is None:
                for r_,ij in two.items():
                    kl=two.get((c-r_)%p)
                    if kl and not set(ij)&set(kl): ch=ij+kl; break
        if ch is None: sys.exit(f"no p-star combination of size <=4 for p={p}")
    for i in ch:
        w,r,h,W=el[i]; used.add(h)
        pairs+=[(h,p)]+[(h,u) for u in W]
        t-=w
    assert (t.denominator%p)!=0
assert P0%t.denominator==0 and t>=0, t
x=int(t*P0)
items=[(P0//(a*c),('pair',a,c)) for a,c in combinations(V0,2)]+[(s,('star',r,U)) for s,r,U in ST]
items=[it for it in items if it[0]<=x]
mask=(1<<(x+1))-1; stages=[1]
for v,_ in items: stages.append((stages[-1]|(stages[-1]<<v))&mask)
if not (stages[-1]>>x)&1: sys.exit(f"residual {t} (= {x}/P_V0) not in G")
for i in range(len(items),0,-1):
    if (stages[i-1]>>x)&1: continue
    v,tag=items[i-1]; x-=v
    if tag[0]=='pair': pairs.append((tag[1],tag[2]))
    else: pairs+=[(tag[1],u) for u in tag[2]]
assert x==0
dens=[a*c for a,c in pairs]
assert all(a!=c and isprime(a) and isprime(c) for a,c in pairs)
assert len(set(dens))==len(dens)
tot=sum(Fraction(1,d) for d in dens)
assert tot==q
print(f"{q} = sum of {len(dens)} distinct 1/(pq); max denominator {max(dens)}; largest prime {max(max(a,c) for a,c in pairs)}; verified exactly")
if len(sys.argv)>2: open(sys.argv[2],"w").write("\n".join(map(str,sorted(dens)))+"\n")
else: print(sorted(dens))
