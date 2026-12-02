import sys, itertools
from cascade import g
def ideals(n,k):
    els=list(itertools.combinations(range(n),k))
    # linear extension: sort by sum then lex (componentwise order respects sum)
    els.sort(key=lambda s:(sum(s),s))
    idx={s:i for i,s in enumerate(els)}
    covers=[]  # lower covers: decrease one coordinate by 1 if still strictly increasing
    for s in els:
        lc=[]
        for p in range(k):
            if s[p]>0 and (p==0 or s[p]-1>s[p-1]):
                t=list(s); t[p]-=1; lc.append(idx[tuple(t)])
        covers.append(lc)
    N=len(els)
    res=[]
    def rec(i,chosen):
        if i==N:
            yield chosen; return
        # option exclude
        yield from rec(i+1,chosen)
        if all((chosen>>c)&1 for c in covers[i]):
            yield from rec(i+1,chosen|(1<<i))
    return els,rec(0,0)
def run(n,k,tmax):
    els,gen=ideals(n,k)
    best=[-10**9]*(tmax+1); arg=[None]*(tmax+1); cnt=0
    for mask in gen:
        cnt+=1
        deg=[0]*n; f=0
        m=mask;i=0
        while m:
            if m&1:
                f+=1
                for v in els[i]: deg[v]+=1
            m>>=1;i+=1
        for t in range(1,tmax+1):
            val=sum(min(d,t) for d in deg)-(k-1)*f
            if val>best[t]: best[t]=val; arg[t]=mask
    print(f"n={n} k={k} shifted families={cnt}")
    bad=[]
    for t in range(1,tmax+1):
        gt=g(t,k)
        print(t,best[t],gt, "OK" if best[t]<=gt else "VIOLATION", "=" if best[t]==gt else "")
        if best[t]>gt: bad.append(t)
    return bad
if __name__=="__main__":
    n,k,tmax=map(int,sys.argv[1:4]); run(n,k,tmax)
