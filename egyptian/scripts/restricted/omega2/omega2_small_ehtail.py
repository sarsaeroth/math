# Erdos-Heilbronn (Dias da Silva-Hamidoune) tail for the BEG increments beyond X2:
#   u_p <= (1/p) * sum of 1/s over the K largest primes s < p,  K = isqrt(4p-3)+1  (K^2 > 4p-7).
# Summed numerically (float64, segmented sieve) for X2 < p <= L, plus an analytic bound beyond L:
#   for p > L >= 2e8: the K window primes are >= 0.9p (pi(p)-pi(0.9p) >> K by Dusart's bounds),
#   so u_p <= K/(0.9 p^2) <= 2.2223 p^{-3/2}; partial summation with pi(x) <= 1.25506 x/log x gives
#   sum_{p>L} <= 1.5*2.2223*1.25506*2 / (sqrt(L) log L) = 8.37/(sqrt(L) log L).
# usage: python3 omega2_small_ehtail.py X2 L
import sys, math
import numpy as np
X2=int(sys.argv[1]); L=int(sys.argv[2])
SEG=10**8
base=np.ones(int(math.isqrt(L))+2,dtype=bool); base[:2]=False
for i in range(2,int(len(base)**0.5)+1):
    if base[i]: base[i*i::i]=False
bp=np.nonzero(base)[0]
carry=np.zeros(0)          # last primes of previous segment (as float)
tot=0.0
for lo in range(0,L+1,SEG):
    hi=min(lo+SEG,L+1)
    s=np.ones(hi-lo,dtype=bool)
    if lo==0: s[:2]=False
    for q in bp:
        if q*q>=hi: break
        st=max(q*q,((lo+q-1)//q)*q)
        s[st-lo::q]=False
    ps=np.nonzero(s)[0].astype(np.float64)+lo
    allp=np.concatenate([carry,ps])
    cs=np.concatenate([[0.0],np.cumsum(1.0/allp)])
    off=len(carry)
    idx=np.arange(off,len(allp))
    p=allp[idx]
    K=np.floor(np.sqrt(4*p-3)).astype(np.int64)+1
    m=p>X2
    if m.any():
        assert (idx[m]-K[m]>=0).all(), "carry too short"
        tot+=float(np.sum((cs[idx[m]]-cs[idx[m]-K[m]])/p[m]))
    carry=allp[-200000:]
rest=1.5*2.2223*1.25506*2/(math.sqrt(L)*math.log(L))
print(f"EH tail: numeric ({X2},{L}] = {tot:.6e}; analytic beyond L <= {rest:.6e}; total <= {tot*(1+1e-9)+rest:.6e}")
