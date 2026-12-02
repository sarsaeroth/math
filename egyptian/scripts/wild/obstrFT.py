import io,sys
_o=sys.stdout; sys.stdout=io.StringIO(); exec(open('obstrF.py').read().split("import time")[0]); sys.stdout=_o
def T(p,n,ce):
    z=ce.count(n)
    if z==n: return True
    sizes=set(n//c for c in ce)-{1}
    if len(sizes)!=1: return True
    s=sizes.pop()
    return (s==p and n//z==p*p) or (p>2 and s==p*p and n//z==p**3)
for key in sorted(set((p,N) for p,N,_,_ in rows)):
    p,N=key; n=p**N
    P=[(ce,ok) for (pp,NN,ce),ok in prof.items() if (pp,NN)==key]
    two=[ce for ce,ok in P if ok]; non=[ce for ce,ok in P if not ok]
    sound=all(F(p,n,ce) and T(p,n,ce) for ce in two)
    kill=sum(not (F(p,n,ce) and T(p,n,ce)) for ce in non)
    left=[ce for ce in non if F(p,n,ce) and T(p,n,ce)]
    print(f"{p}^{N}: non-local {len(non)}; F+T sound: {sound}; kills {kill}/{len(non)}")
    from collections import Counter
    for ce in left: print("    survivor: |Z|=",ce.count(n)," sizes",sorted(Counter(n//c for c in ce).items()))
