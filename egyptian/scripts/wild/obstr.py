import re
from collections import defaultdict, Counter
rows=[]
for line in open('profiles_rank.txt').read().replace('\\\n','').splitlines():
    m=re.match(r'(\d+) (\d+) (\d+) \[ (.*) \]',line.strip())
    if not m: continue
    p,N,rk=map(int,m.groups()[:3]); ce=tuple(sorted(int(x) for x in m.group(4).split(',')))
    rows.append((p,N,rk,ce))
prof=defaultdict(lambda: False)
for p,N,rk,ce in rows: prof[(p,N,ce)] |= (rk<=2)
def A(p,n,ce):
    z=ce.count(n); return ce[0]**2 <= n*z
def B(p,n,ce):
    z=ce.count(n)
    if z==n: return True
    thr=n*z/ce[0]          # elements with centralizer <= thr have class size >= cmin/z
    return sum(n//c for c in ce if c<=thr) >= n - n//p**2
def C(p,n,ce):
    z=ce.count(n)
    if z==n: return True
    sizes=[n//c for c in ce]; T=ce[0]/z
    forced=sum(s for s in sizes if s<T)
    optional=[s for s in sizes if s>=T]
    target=n//p**2 - forced
    if target<0: return False
    reach=1
    for s in optional: reach |= reach<<s
    return (reach>>target)&1==1
tests={'A':A,'B':B,'C':C}
for key in sorted(set((p,N) for p,N,_,_ in rows)):
    p,N=key; n=p**N
    P=[(ce,ok) for (pp,NN,ce),ok in prof.items() if (pp,NN)==key]
    two=[ce for ce,ok in P if ok]; non=[ce for ce,ok in P if not ok]
    line=f"{p}^{N}: classeqs {len(P)}, 2-gen {len(two)}, non-local {len(non)};"
    sound=all(all(t(p,n,ce) for t in tests.values()) for ce in two)
    killed={k:sum(not t(p,n,ce) for ce in non) for k,t in tests.items()}
    allk=sum(not all(t(p,n,ce) for t in tests.values()) for ce in non)
    print(line,"sound on 2-gen:",sound,"killed:",killed,"any:",allk)
