# BEG increments for primes p in (X1, X2], certified by window coverage.
#
# When p is added, the generators are the residues P_old/s (mod p), s < p in the current set, with
# weight 1/(s p).  Since P_old/s = (P_old mod p) * s^{-1} and multiplying by the unit P_old mod p
# permutes Z/p, coverage and the max-min cost are the same as for {s^{-1} mod p}.
# Take s = the largest primes below p, one at a time, until the subset sums cover Z/p
# (Python big-int bitset, cyclic shifts).  Then U_p/P_new <= (1/p) * sum_{s used} 1/s.
# Reserved edges: if p is a pool centre h (omega2_small_pools_X1.pkl) its partners {p_h} u W_h are
# skipped; star centres of G only reserve edges into V0 = primes <= 23, which the window never
# reaches (checked).
#
# usage: python3 omega2_small_window.py X1 X2 [nproc] [XS]   (primes in (XS,X2], XS defaults to X1)
import sys, time, math, pickle
from multiprocessing import Pool
from sympy import primerange

X1=int(sys.argv[1]); X2=int(sys.argv[2]); NPROC=int(sys.argv[3]) if len(sys.argv)>3 else 16
XS=int(sys.argv[4]) if len(sys.argv)>4 else X1
PS=list(primerange(2,X2+1))
RES={}
for q,lst in pickle.load(open(f"omega2_small_pools_{X1}.pkl","rb"))['chosen'].items():
    for h,W in lst: RES[h]={q,*W}

def one(i):
    p=PS[i]; mask=(1<<p)-1; S=1; acc=[]; j=i-1
    while S!=mask:
        s=PS[j]
        if p in RES and s in RES[p]: j-=1; continue
        r=pow(s,-1,p)
        S|=((S<<r)|(S>>(p-r)))&mask; acc.append(1.0/s); j-=1
    return p, math.fsum(acc)/p, len(acc), PS[j+1]

if __name__=="__main__":
    t=time.time()
    idx=[i for i,p in enumerate(PS) if p>XS]
    tot=0.0; kmax=0; minwin=10**18
    with Pool(NPROC) as pool:
        for p,u,k,lo in pool.imap(one, idx, chunksize=64):
            tot+=u; kmax=max(kmax,k); minwin=min(minwin,lo)
    assert minwin>23
    # float safety margin: relative 1e-9 (each term is a sum of <100 doubles)
    print(f"primes in ({XS},{X2}]: {len(idx)};  sum u_p <= {tot*(1+1e-9):.6e};  max window {kmax}; "
          f"lowest window prime {minwin};  {time.time()-t:.0f}s")
