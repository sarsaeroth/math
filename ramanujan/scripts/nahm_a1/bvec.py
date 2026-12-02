"""Direction 2: scan linear terms b (in p-units, p=q^{1/2}) for (C3,A1),(B3,A1); flag those whose
q-parity parts are each a single periodic product."""
import numpy as np, itertools, sys
import family as F
sys.path.insert(0,'../nahm_a1'); from prod import prod_exps
def nahmb(X,r,b,L):
    G=F.G_of(X,r); out=np.zeros(L,dtype=object); R=int(np.sqrt(2*L))+6
    cache={}
    for n in itertools.product(range(R),repeat=r):
        e2=sum(G[i][j]*n[i]*n[j] for i in range(r) for j in range(r))
        e=e2//2+sum(b[i]*n[i] for i in range(r))
        if e>=L: continue
        t=np.zeros(L-e,dtype=object); t[0]=1
        for i in range(r):
            if n[i]:
                k=(G[i][i],n[i])
                if k not in cache: cache[k]=F.inv_poch(L,G[i][i],n[i])
                t=np.convolve(t,cache[k][:L-e])[:L-e]
        out[e:]+=t
    return out
def per(a):
    for P in range(1,len(a)//2):
        if all(a[i]==a[i+P] for i in range(len(a)-P)): return P
    return None
def analyse(f):
    res=[]
    for par in (0,1):
        part=list(f[par::2])
        nz=[i for i,v in enumerate(part) if v]
        if not nz: res.append(('empty',)); continue
        k=nz[0]; part=part[k:]; lead=int(part[0])
        if not all(int(v)%lead==0 for v in part): return None
        e=prod_exps([int(v)//lead for v in part],len(part)); P=per(e)
        if P is None or P>24: return None
        res.append((par,k,lead,P,e[:P]))
    return res
if __name__=='__main__':
    L=130
    for X in 'CB':
        for b in itertools.product(range(0,5),repeat=3):
            f=nahmb(X,3,b,L); a=analyse(f)
            if a: print(X,'b(p-units)=',b,a,flush=True)
