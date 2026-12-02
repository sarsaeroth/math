import numpy as np, sys, time
from sympy import primerange
def items_k(k, L, odd=False):
    ps=[p for p in primerange(2, L//1+2 if k==1 else max(200, L//(3**(k-1)) + 2)) if not (odd and p==2)]
    out=[]
    def rec(start, cur, depth):
        if depth==k: out.append(cur); return
        for i in range(start,len(ps)):
            m=cur
            for j in range(i, i+(k-depth)):
                if j>=len(ps): return
                m*=ps[j]
            if m>L: break
            rec(i+1, cur*ps[i], depth+1)
    rec(0,1,0); return sorted(out)
def last_zero(items, L):
    bits=np.zeros(L+1,dtype=bool); bits[0]=True
    for x in items: bits[x:] |= bits[:L+1-x]
    return int(np.nonzero(~bits)[0][-1])
if __name__=="__main__":
    A={1:6,2:23,3:299,4:3439,5:51637,6:894211,7:19027139,8:471289681}
    from math import prod
    for j,L in [(1,1000),(2,20000),(3,200000),(4,3000000),(5,40000000)]:
        b=last_zero(items_k(j,L,odd=True),L)
        k=j+1; O1=prod(list(primerange(3,200))[:k])
        print(f"b({j})={b}  (L={L}) | a({k})={A[k]}  O1={O1}  O1+2b={O1+2*b}  ratio a/(O1+2b)={A[k]/(O1+2*b):.4f}", flush=True)
