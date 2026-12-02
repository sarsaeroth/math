# ell_inf for omega=2 when one prime s (index >= 304) is excluded from the prime sequence: exact steps n<=299 unchanged.
import math, sys
from sympy import primerange
allp=list(primerange(2,3_000_000))
exact_part=0.137433+0.061610       # from omega2_ell.py (n=7..299, unaffected when s is beyond p_303)
for sidx in [304, 1000, 10000, 100000]:
    s=allp[sidx-1]; ps=[p for p in allp if p!=s]
    tail=0.0
    for n in range(300, len(ps)-3):
        p=ps[n+2]; K=math.isqrt(4*p-3)+1
        if K>n+2: print("Olson fails",n); break
        tail+=sum(1.0/(ps[i]*p) for i in range(n+2-K, n+2))
    print(f"exclude s=p_{sidx}={s}: Olson tail {tail:.6f}, ell_inf <= {exact_part+tail:.6f}")
