# Exhaustive test of Conjecture B and Lew's conjecture, all t, on every ridge-connected pure (k-1)-complex
# with at most FMAX facets (up to isomorphism). Usage: enum_gen.py k FMAX
# Both conjectures are preserved by unions without common ridges, so this covers all complexes whose
# ridge-components have at most FMAX facets.
import sys, itertools, numpy as np, time
from math import comb
from common import g
k=int(sys.argv[1]); FMAX=int(sys.argv[2])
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
    def rec(col):
        col=refine(tris,col,n)
        cells={}
        for v,c in enumerate(col): cells.setdefault(c,[]).append(v)
        if len(cells)==n:
            lab=tuple(sorted(tuple(sorted(col[v] for v in T)) for T in tris))
            if best[0] is None or lab<best[0]: best[0]=lab
            return
        c0=min(c for c in cells if len(cells[c])>1)
        for v in cells[c0]:
            new=[2*c for c in col]; new[v]=2*col[v]-1
            rec(new)
    rec([0]*n)
    return best[0]
def ridges(T): return [T[:i]+T[i+1:] for i in range(k)]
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
def is_pm(tris):
    deg={}
    for T in tris:
        for r in ridges(T): deg[r]=deg.get(r,0)+1
    return max(deg.values())<=2
G=[g(t,k) for t in range(0,FMAX+2)]
level={canon((tuple(range(k)),),k)}
t0=time.time()
for f in range(1,FMAX+1):
    if f>1:
        new=set()
        for tris in level:
            for ch,n in children(tris):
                new.add(canon(ch,n))
        level=new
    wB={}; wL={}; argB={}; wLpm={}
    for tris in level:
        ev=np.sort(np.linalg.eigvalsh(gram(tris)))[::-1]
        cs=np.cumsum(ev)
        pm=is_pm(tris)
        for t in range(1,f+1):
            b=cs[t-1]-(k-1)*f-G[t]; l=cs[t-1]-f-comb(t,2)-(k-1)*t
            if b>wB.get(t,-9e9): wB[t]=b; argB[t]=tris
            if l>wL.get(t,-9e9): wL[t]=l
            if pm and l>wLpm.get(t,-9e9): wLpm[t]=l
    print(f"k={k} f={f}: {len(level)} classes; max_t(excess_t-g_k(t))={max(wB.values()):.3e}; max_t(S_t-Lew)={max(wL.values()):.3e}; [{time.time()-t0:.0f}s]")
    print("   per t  B  :", " ".join(f"{t}:{wB[t]:.3f}" for t in sorted(wB)))
    print("   per t  Lew:", " ".join(f"{t}:{wL[t]:.3f}" for t in sorted(wL)), flush=True)
    if wLpm: print("   per t  Lew, pseudomanifolds only:", " ".join(f"{t}:{wLpm[t]:.3f}" for t in sorted(wLpm)), flush=True)
