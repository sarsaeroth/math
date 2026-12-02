import io,sys
_o=sys.stdout; sys.stdout=io.StringIO(); exec(open('obstrFT.py').read().split("for key in")[0]); sys.stdout=_o
sys.stdout=sys.__stdout__
from itertools import combinations_with_replacement
def P(p,n,ce):
    z=ce.count(n)
    if z==n: return True
    Np=sum(n//c for c in ce if n//c==p)
    if Np%z: return False
    t=Np//z; maxu=0
    while p**maxu<=n: maxu+=1
    return any(sum(p**u-1 for u in us)==t for us in combinations_with_replacement(range(maxu),p+1))
from collections import Counter
for key in sorted(set((p,N) for p,N,_,_ in rows)):
    p,N=key; n=p**N
    Pr=[(ce,ok) for (pp,NN,ce),ok in prof.items() if (pp,NN)==key]
    two=[ce for ce,ok in Pr if ok]; non=[ce for ce,ok in Pr if not ok]
    allc=lambda ce: F(p,n,ce) and T(p,n,ce) and P(p,n,ce)
    print(f"{p}^{N}: F+T+P sound: {all(allc(ce) for ce in two)}; kills {sum(not allc(ce) for ce in non)}/{len(non)}")
