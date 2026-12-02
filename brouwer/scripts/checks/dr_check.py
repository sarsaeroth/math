import itertools, numpy as np, random
from shifted import ideals
random.seed(1)
for n,k in [(6,3),(7,3),(7,4)]:
    els,gen=ideals(n,k); fams=list(gen); worst=0
    for mask in random.sample(fams,min(60,len(fams))):
        F=[els[i] for i in range(len(els)) if mask>>i&1]
        if not F: continue
        faces=list(itertools.combinations(range(n),k-1)); fi={s:i for i,s in enumerate(faces)}
        B=np.zeros((len(faces),len(F)))
        for c,S in enumerate(F):
            for p in range(k):
                B[fi[S[:p]+S[p+1:]],c]=(-1)**p
        ev=np.sort(np.linalg.eigvalsh(B@B.T))[::-1]
        deg=[sum(v in S for S in F) for v in range(n)]
        conj=[sum(d>=j for d in deg) for j in range(1,len(ev)+1)]
        worst=max(worst,np.max(np.abs(ev-np.array(conj))))
    print(n,k,"max |spec - conj degree| =",worst)
