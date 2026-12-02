# Star-augmented omega=2 base.
#
# For U subset of V0 (|U|>=2) let N_U = sum_{u in U} P_U/u.  If r is a prime, r not in V0, r | N_U,
# then the "star" {1/(r u) : u in U} has sum e1(U)/r = (N_U/r)/P_U, whose denominator divides P_U
# (no r!).  So a star is an omega=2 block whose total lives on the lattice (1/P_V0)Z.
# G := subset sums of {1/(uv): u<v in V0} together with ONE star per centre r (centres distinct, > RMIN).
# Distinct centres => all unit fractions 1/(r u) are distinct and distinct from the pairs inside V0.
#
# This script computes G cap [0, M] exactly (Python big-int bitset at scale P_V0) and reports
# the largest x <= M (in units 1/P_V0) NOT in G, i.e. the gap-free floor gamma_G of G provided
# M >= floor of L(V0) (then L(V0) subset G covers the rest up to the middle, see README).
#
# usage: python3 omega2_small_stars.py PMAX RMIN M_INT [maxstars]
import sys, time
from itertools import combinations
from math import prod
from sympy import primerange, factorint
from fractions import Fraction

def stars(V0, RMIN, pick="min"):
    P=prod(V0); best={}
    for k in range(2,len(V0)+1):
        for U in combinations(V0,k):
            PU=prod(U); NU=sum(PU//u for u in U)
            for r in factorint(NU):
                if r in V0 or r<RMIN: continue
                w=Fraction(NU//r, PU)          # = e1(U)/r
                if r not in best or (pick=="min" and w<best[r][0]):
                    best[r]=(w,U)
    out=[]
    for r,(w,U) in best.items():
        assert (w*P).denominator==1 and w==Fraction(sum(prod(U)//u for u in U),prod(U)*r)
        out.append((int(w*P), r, U))
    out.sort()
    return out

def build_G(V0, RMIN, exclude=()):
    """Return (P, star list, full bitset of G=Sigma(items) as int, total sigma in units 1/P)."""
    P=prod(V0)
    st=[x for x in stars(V0,RMIN) if x[1] not in exclude]
    items=[P//(a*b) for a,b in combinations(V0,2)]+[s for s,_,_ in st]
    sig=sum(items); B=1
    for x in sorted(items): B|=B<<x
    return P, st, B, sig

if __name__=="__main__":
    # usage: python3 omega2_small_stars.py PMAX RMIN
    PMAX=int(sys.argv[1]); RMIN=int(sys.argv[2])
    V0=list(primerange(2,PMAX+1)); t=time.time()
    P,st,B,sig=build_G(V0,RMIN)
    assert B.bit_length()==sig+1
    print(f"V0=primes<={PMAX}, P={P}, centres>={RMIN}: {len(st)} stars, star weight {sum(s for s,_,_ in st)/P:.6f}, "
          f"sigma_G={sig} ({sig/P:.6f}), {time.time()-t:.1f}s", flush=True)
    half=sig//2
    low=B&((1<<(half+1))-1); full=(1<<(half+1))-1
    z=(full^low).bit_length()-1          # largest missing x <= sigma/2 (G symmetric)
    print(f"G contains every integer in [{z+1}, sigma-{z+1}];  gamma_G = {z+1}/P = {(z+1)/P:.3e}")
    for f in [1e-6,1e-5,1e-4,1e-3]:
        X=int(f*P); seg=B&((1<<(X+1))-1)
        print(f"  density of G on [0,{f}]: {bin(seg).count('1')/(X+1):.4f}")
