import sys
from shifted import ideals
from cascade import g
def run(n,k):
    els,gen=ideals(n,k); tmax=max(1,len(els))
    from math import comb
    tmax=comb(n-1,k-1)+5
    best=[-10**9]*(tmax+1); cnt=0
    for mask in gen:
        cnt+=1; deg=[0]*n; f=0; m=mask; i=0
        while m:
            if m&1:
                f+=1
                for v in els[i]: deg[v]+=1
            m>>=1; i+=1
        for t in range(1,tmax+1):
            val=sum(min(d,t) for d in deg)-(k-1)*f
            if val>best[t]: best[t]=val
    viol=[t for t in range(1,tmax+1) if best[t]>g(t,k)]
    eq=[t for t in range(1,tmax+1) if best[t]==g(t,k)]
    # largest T such that equality for all t<=T
    T=0
    while T+1<=tmax and best[T+1]==g(T+1,k): T+=1
    print(f"| {n} | {k} | {cnt} | 1..{tmax} | {len(viol)} | equality for all t ≤ {T} |", flush=True)
for a in sys.argv[1:]:
    n,k=map(int,a.split(',')); run(n,k)
