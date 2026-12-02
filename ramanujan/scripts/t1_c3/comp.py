"""Scan linear terms b for (C3,T1),(B3,T1): which f_b are single periodic products (period <= 72)?"""
import numpy as np, itertools, sys, pickle
sys.path.insert(0,'../nahm_a1'); sys.path.insert(0,'../nahm_a1'); import family as F
from prod import prod_exps
L=int(sys.argv[2]) if len(sys.argv)>2 else 130
X=sys.argv[1]
G,D={'C':([[2,-1,0],[-1,2,-2],[0,-2,4]],[1,1,2]),'B':([[4,-2,0],[-2,4,-2],[0,-2,2]],[2,2,1])}[X]
BMIN,BMAX=-3,7
terms=[]; R=60; cache={}
for n in itertools.product(range(R),repeat=3):
    q0=sum(G[i][j]*n[i]*n[j] for i in range(3) for j in range(3))//2
    if q0+BMIN*sum(n)>=L: continue
    t=np.zeros(L,dtype=object); t[0]=1
    for i in range(3):
        if n[i]:
            k=(D[i],n[i])
            if k not in cache: cache[k]=F.inv_poch(L,D[i],n[i])
            t=np.convolve(t,cache[k])[:L]
    terms.append((n,q0,t))
print(len(terms),'terms',flush=True)
def per(a):
    for P in range(1,min(73,len(a)//2)):
        if all(a[i]==a[i+P] for i in range(len(a)-P)): return P
    return None
found=[]
for b in itertools.product(range(BMIN,BMAX+1),repeat=3):
    f=np.zeros(L,dtype=object); bad=False
    for n,q0,t in terms:
        e=q0+sum(b[i]*n[i] for i in range(3))
        if e<0: bad=True; break
        if e<L: f[e:]+=t[:L-e]
    if bad: continue
    k=next(i for i,v in enumerate(f) if v); s=list(f[k:]); lead=int(s[0])
    if not all(int(v)%lead==0 for v in s): continue
    ex=prod_exps([int(v)//lead for v in s],len(s)); P=per(ex)
    if P: print(X,'b=',b,'k',k,'lead',lead,'P',P,ex[:P],flush=True); found.append((b,k,lead,P,ex[:P]))
pickle.dump(found,open(f'comp_{X}.pkl','wb'))
print('done')
