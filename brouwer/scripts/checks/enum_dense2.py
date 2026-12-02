# Exhaustive test of Conjecture B (all t) on every ridge-connected pure (k-1)-complex with exactly FSTAR facets
# and at least ESTAR adjacent facet pairs.  Usage: enum_dense.py k FSTAR ESTAR
# Pruning: a ridge-connected complex with f+1 facets and e pairs has a facet whose removal leaves a ridge-connected
# complex with f facets and at least e-f pairs.  So level f keeps exactly the classes with e >= e_f,
# e_f = ESTAR - sum_{i=f}^{FSTAR-1} i.
import sys, numpy as np, time
from math import comb
from common import g
k=int(sys.argv[1]); FSTAR=int(sys.argv[2]); ESTAR=int(sys.argv[3])
thr={f: max(0, ESTAR-sum(range(f,FSTAR))) for f in range(1,FSTAR+1)}
def refine(tris, col, n):
    inc=[[] for _ in range(n)]
    for T in tris:
        for v in T: inc[v].append(T)
    while True:
        sig=[]
        for v in range(n):
            s=sorted(tuple(sorted(col[u] for u in T if u!=v)) for T in inc[v])
            sig.append((col[v],tuple(s)))
        order=sorted(set(sig)); rk={s:i for i,s in enumerate(order)}
        new=[rk[s] for s in sig]
        if len(order)==len(set(col)): return new
        col=new
def canon(tris, n):
    best=[None]
    S=set(tris)
    def swap_is_aut(u,v):
        for T in tris:
            if (u in T)!=(v in T):
                if tuple(sorted(v if x==u else (u if x==v else x) for x in T)) not in S: return False
        return True
    def rec(col):
        col=refine(tris,col,n)
        cells={}
        for v,c in enumerate(col): cells.setdefault(c,[]).append(v)
        if len(cells)==n:
            lab=tuple(sorted(tuple(sorted(col[v] for v in T)) for T in tris))
            if best[0] is None or lab<best[0]: best[0]=lab
            return
        c0=min(c for c in cells if len(cells[c])>1)
        # twin pruning: if swapping u and v is an automorphism (preserving the colouring), the two branches give
        # the same set of leaf labellings, so one representative per twin class suffices.
        reps=[]
        for v in cells[c0]:
            if not any(swap_is_aut(u,v) for u in reps): reps.append(v)
        for v in reps:
            new=[2*c for c in col]; new[v]=2*col[v]-1
            rec(new)
    rec([0]*n)
    return best[0]
def ridges(T): return [T[:i]+T[i+1:] for i in range(k)]
def nadj(tris):
    deg={}
    for U in tris:
        for r in ridges(U): deg[r]=deg.get(r,0)+1
    return sum(d*(d-1)//2 for d in deg.values())
def children(tris):
    n=1+max(max(T) for T in tris)
    S=set(tris)
    R={r for T in tris for r in ridges(T)}
    out=set()
    for r in R:
        rs=set(r)
        for c in range(n+1):
            if c in rs: continue
            T=tuple(sorted(r+(c,)))
            if T not in S: out.add(T)
    return [(tris+(T,), max(n, T[-1]+1)) for T in out]
def gram(tris):
    f=len(tris); idx={}; ent=[]
    for j,T in enumerate(tris):
        for i,r in enumerate(ridges(T)):
            ent.append((idx.setdefault(r,len(idx)),j,(-1)**i))
    M=np.zeros((len(idx),f))
    for r,c,s in ent: M[r,c]=s
    return M.T@M
G=[g(t,k) for t in range(0,FSTAR+2)]
level={canon((tuple(range(k)),),k)}
t0=time.time()
for f in range(2,FSTAR+1):
    new=set()
    for tris in level:
        for ch,n in children(tris):
            if nadj(ch)>=thr[f]: new.add(canon(ch,n))
    level=new
    w={}
    for tris in level:
        cs=np.cumsum(np.sort(np.linalg.eigvalsh(gram(tris)))[::-1])
        for t in range(1,f+1): w[t]=max(w.get(t,-9e9), cs[t-1]-(k-1)*f-G[t])
    print(f"k={k} f={f}: {len(level)} classes with e >= {thr[f]}  [{time.time()-t0:.0f}s]; max(excess_t-g_k(t)) per t: "+" ".join(f"{t}:{w[t]:.3f}" for t in sorted(w)),flush=True)
wB={}
for tris in level:
    cs=np.cumsum(np.sort(np.linalg.eigvalsh(gram(tris)))[::-1])
    for t in range(1,FSTAR+1):
        wB[t]=max(wB.get(t,-9e9), cs[t-1]-(k-1)*FSTAR-G[t])
print(f"RESULT k={k} f={FSTAR} e>={ESTAR}: {len(level)} classes; max over classes of excess_t - g_k(t):")
print("   "+" ".join(f"{t}:{wB[t]:.4f}" for t in sorted(wB)))
