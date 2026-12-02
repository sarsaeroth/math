# "p-star" pools for the primes p in (max V0, X1].
#
# A p-star is (h, p, W) with W a nonempty subset of V0, h a prime > X1 with h | P_W + p*N_W
# (N_W = sum_{u in W} P_W/u).  Its unit fractions 1/(h p), 1/(h u) (u in W) sum to
#     w = (1/h)(1/p + e1(W)) = ((P_W + p N_W)/h) / (p P_W),
# which has no h in the denominator, and p*w == 1/h (mod p).  So a set of p-stars fixes the
# p-adic class of a target at cost = sum of their weights, without introducing new primes.
#
# For each p we collect a pool (centres distinct, disjoint from the used parts of other pools and
# from the star centres of G), and certify an upper bound c_p on max_class min cost by greedy coverage:
# add pool elements in order of increasing weight until the subset sums of {h^{-1} mod p}
# cover Z/p; c_p := (exact) sum of those weights.
#
# usage: python3 omega2_small_pools.py X1 [nproc]     (V0 = primes <= 23, G centres >= 29)
import sys, time, pickle
from math import prod
from fractions import Fraction
from itertools import combinations
from multiprocessing import Pool
from sympy import primerange, factorint
from omega2_small_stars import stars

V0=list(primerange(2,24)); P0=prod(V0)
SUBS=[]
for k in range(1,len(V0)+1):
    for W in combinations(V0,k):
        PW=prod(W); SUBS.append((W,PW,sum(PW//u for u in W)))
X1=int(sys.argv[1]); NPROC=int(sys.argv[2]) if len(sys.argv)>2 else 16

def cands(p):
    out=[]
    for W,PW,NW in SUBS:
        n=PW+p*NW
        for h in factorint(n):
            if h>X1: out.append((h,W,n))
    return p,out

def cover(p, elems):
    """elems: list of (weight Fraction, residue). Greedy: returns (bound, count) or None."""
    mask=(1<<p)-1; S=1; tot=Fraction(0); k=0
    for w,r in elems:
        if r==0: continue
        S|=((S<<r)|(S>>(p-r)))&mask; tot+=w; k+=1
        if S==mask: return tot,k
    return None

if __name__=="__main__":
    t=time.time()
    gcent={r for _,r,_ in stars(V0,29)}
    Q=[p for p in primerange(24,X1+1)]
    with Pool(NPROC) as pool:
        res=dict(pool.map(cands,Q,chunksize=8))
    print(f"factored {len(Q)} x {len(SUBS)} numbers in {time.time()-t:.0f}s",flush=True)
    used=set(gcent); chosen={}; worst=(0,None); total=0   # units 10^-30, each c_p rounded UP
    for p in Q:
        best={}
        for h,W,n in res[p]:
            if h in used: continue
            w=Fraction(n//h, p*prod(W))
            assert w==Fraction(1,h)*(Fraction(1,p)+sum(Fraction(1,u) for u in W))
            assert n%h==0 and h not in V0 and h!=p
            if h not in best or w<best[h][0]: best[h]=(w,W)
        elems=sorted((w,pow(h,-1,p),h,W) for h,(w,W) in best.items())
        c=cover(p,[(w,r) for w,r,_,_ in elems])
        if c is None: print("NO COVER at p=",p); sys.exit(1)
        bound,k=c
        chosen[p]=[(h,W) for w,r,h,W in elems if r!=0][:k]
        used.update(h for h,_ in chosen[p])   # reserve the centres actually needed (pools disjoint)
        total+=-((-bound.numerator*10**30)//bound.denominator)
        if bound>worst[0]: worst=(bound,p)
    total=Fraction(total,10**30)
    print(f"sum over p in (23,{X1}] of c_p <= {float(total):.6e}  (exact upper bound: {total.numerator}/10^30)")
    print(f"largest c_p = {float(worst[0]):.3e} at p={worst[1]};  {time.time()-t:.0f}s")
    pickle.dump({'X1':X1,'total':total,'chosen':chosen},open(f"omega2_small_pools_{X1}.pkl","wb"))
