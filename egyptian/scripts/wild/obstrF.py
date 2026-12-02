import sys
from functools import lru_cache
from collections import Counter
sys.setrecursionlimit(10000)
exec(open('obstr.py').read().split("tests={")[0])   # reuse rows/prof/A/B/C
def F(p,n,ce):
    z=ce.count(n)
    if z==n: return True
    sizes=Counter(n//c for c in ce)          # class size -> multiplicity
    dist=sorted(sizes)                       # ascending
    PHI=n//p**2; L=n//p-n//p**2; Q=n//z
    for a in dist:
        for b in dist:
            if b<a or a*b<Q or b*b<Q: continue
            @lru_cache(maxsize=None)
            def go(idx, rphi, rl1, rest):
                if idx==len(dist):
                    return rphi==0 and rl1==0 and all(r==0 for r in rest)
                s=dist[idx]; mult=sizes[s]
                # distribute mult copies of size s among phi, L1 (if s>=a), others (if s>=b)
                def place(k, rphi, rl1, rest, j):
                    # j: index into 'rest' lines to place remaining k
                    if k==0: return go(idx+1, rphi, rl1, tuple(sorted(rest)))
                    # put into phi
                    if s<=rphi and place(k-1, rphi-s, rl1, rest, j): return True
                    if s>=a and s<=rl1 and place(k-1, rphi, rl1-s, rest, j): return True
                    if s>=b:
                        seen=set()
                        for t in range(len(rest)):
                            if rest[t]>=s and rest[t] not in seen:
                                seen.add(rest[t])
                                nr=list(rest); nr[t]-=s
                                if place(k-1, rphi, rl1, tuple(nr), j): return True
                    return False
                return place(mult, rphi, rl1, rest, 0)
            # center classes (size 1) must go to phi: size-1 classes can only be in phi since a,b>=? enforce
            if a==1: continue
            if go(0, PHI, L, tuple([L]*p)): return True
    return False
import time
for key in sorted(set((p,N) for p,N,_,_ in rows)):
    p,N=key; n=p**N
    P=[(ce,ok) for (pp,NN,ce),ok in prof.items() if (pp,NN)==key]
    two=[ce for ce,ok in P if ok]; non=[ce for ce,ok in P if not ok]
    t=time.time()
    sound=all(F(p,n,ce) for ce in two)
    kill=sum(not F(p,n,ce) for ce in non)
    print(f"{p}^{N}: non-local {len(non)}; F sound on 2-gen: {sound}; F kills {kill}/{len(non)}  ({time.time()-t:.1f}s)")
