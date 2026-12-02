# Tests of stated claims:
#  (A) weighted-Gershgorin bound: for every real d>0, S_t(L) <= t*max_F sum_{G<F} min(d_G,d) + sum_G (d_G-d)_+
#  (B) approximate Conjecture B: excess_t <= KK_k(k t) = g_k(kt) - kt
#  (C) Lew's conjecture for shifted families (derived from Conjecture B for shifted + complement duality)
#  (D) dual-refined Lew bound: on N vertices S_u <= f + uN - C(N,k) + g_k(C(N-1,k-1)-u) for shifted families
from common import *
random.seed(7)
wA=wB=-9e9; n=0
for trial in range(3000):
    k=random.choice([3,3,4,5]); N=random.randint(k+1,k+5)
    allf=list(itertools.combinations(range(N),k)); p=random.random()**2
    X=[F for F in allf if random.random()<p]
    if not X: continue
    n+=1
    ev=spec(X,k); cs=np.cumsum(ev); f=len(X)
    deg={}
    for F in X:
        for i in range(k): r=F[:i]+F[i+1:]; deg[r]=deg.get(r,0)+1
    for t in range(1,f+1):
        ex=cs[t-1]-(k-1)*f
        wB=max(wB, ex-(g(k*t,k)-k*t))
        for d in set(deg.values())|{1.5,2.5}:
            rhs=t*max(sum(min(deg[F[:i]+F[i+1:]],d) for i in range(k)) for F in X)+sum(max(dg-d,0) for dg in deg.values())
            wA=max(wA,cs[t-1]-rhs)
print(n,"random complexes: max violation (A) =",wA," (B) =",wB)
def shifted_random(N,k):
    allf=list(itertools.combinations(range(N),k))
    gens=random.sample(allf,min(len(allf),random.randint(1,4)))
    return [F for F in allf if any(all(a<=b for a,b in zip(F,Gn)) for Gn in gens)]
wC=wD=-9e9; n=0; eqD=0
for trial in range(1500):
    k=random.choice([2,3,3,4,5]); N=random.randint(k+1,k+5)
    X=shifted_random(N,k); f=len(X); ev=spec(X,k); cs=np.cumsum(ev); T=comb(N-1,k-1); n+=1
    for u in range(1,min(f,T)+1):
        wC=max(wC,cs[u-1]-f-comb(u,2)-(k-1)*u)
        v=cs[u-1]-f-(u*N-comb(N,k)+g(T-u,k)); wD=max(wD,v); eqD+=abs(v)<1e-9
print(n,"random shifted families: max (S_u - Lew bound) =",wC,"; max (S_u - refined bound) =",wD,"; equalities in refined:",eqD)
