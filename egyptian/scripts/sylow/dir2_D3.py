exec(open("dir2_D2.py").read().split("conf=Counter(); bad=[]")[0])
import re
from collections import defaultdict
# allowed element-distributions of p-groups: (p, |P|, |Z(P)|) -> set of tuples (count of elements with class size p^c, c=0..)
allowed=defaultdict(set)
for l in open('dir2_pprof.txt').read().replace('\\\n','').splitlines():
    m=re.match(r'(\d+) (\d+) (\d+) \[ (.*) \]',l.strip())
    p,k,z=int(m.group(1)),int(m.group(2)),int(m.group(3))
    cs=[int(x) for x in m.group(4).split(',')]
    vec=[0]*(k+1)
    for s in cs: vec[vp(s,p)]+=s
    allowed[(p,p**k,z)].add(tuple(vec))
def D3(n,p,cs):
    Pp=p**vp(n,p); idx=n//Pp; a=vp(n,p)
    S=sum(Fraction(s, p**vp(s,p)) for s in cs)
    if S.denominator!=1 or S.numerator%idx: return False
    K=S.numerator//idx
    Np=sum(s for s in cs if s%p); M=n//Np; zP=p**vp(Np,p)
    targets=allowed.get((p,Pp,zP))
    if targets is None: return D2(n,p,cs)          # no data: fall back
    cand=[s for s in cs if M%s==0 and s<=Pp]
    if 1 not in cand: return False
    cand.remove(1)
    start=[0]*(a+1); start[0]=1
    reach={(1,tuple(start))}
    for s in cand:
        c=vp(s,p); new=set()
        for cnt,vec in reach:
            if cnt+1>K: continue
            v=list(vec); v[c]+=s
            if sum(v)>Pp: continue
            new.add((cnt+1,tuple(v)))
        reach|=new
    return any((K,t) in reach for t in targets)
conf=Counter(); bad=[]
for n,i,tr,cs in rows:
    for p,normal,_ in tr:
        d=D3(n,p,cs); conf[(normal,d)]+=1
        if d!=normal: bad.append((n,i,p))
print("confusion (normal, D3):",dict(conf)); print("mismatches:",len(bad),bad[:20])
