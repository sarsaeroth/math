exec(open("dir2_E.py").read().split("\nconf=Counter(); bad=[]")[0])
# per-P data keyed by (p,k,i): Z, cM tuple, element distribution vector
import re
Pinfo={}
for l in open('dir2_maxcent.txt').read().replace('\\\n','').splitlines():
    m=re.match(r'(\d+) (\d+) (\d+) (\d+) \[ ?(.*?) ?\]$',l.strip())
    p,k,i,z=map(int,m.groups()[:4]); cs=[int(x) for x in m.group(5).split(',')] if m.group(5).strip() else []
    Pinfo[(p,k,i)]=dict(z=z,cM=tuple(c//z for c in cs))
# element distributions per P: regenerate order-aligned from dir2_pprof (same loop order -> same i)
cnt=defaultdict(int)
for l in open('dir2_pprof.txt').read().replace('\\\n','').splitlines():
    m=re.match(r'(\d+) (\d+) (\d+) \[ (.*) \]',l.strip())
    p,k=int(m.group(1)),int(m.group(2)); cnt[(p,k)]+=1; i=cnt[(p,k)]
    css=[int(x) for x in m.group(4).split(',')]
    vec=[0]*(k+1)
    for s in css: vec[vp(s,p)]+=s
    if (p,k,i) in Pinfo: Pinfo[(p,k,i)]['vec']=tuple(vec)
byorder=defaultdict(list)
for (p,k,i),d in Pinfo.items(): byorder[(p,p**k,d['z'])].append(d)
def EP(n,p,cs):
    Pp=p**vp(n,p); a=vp(n,p); idx=n//Pp
    Np=sum(s for s in cs if s%p); zP=p**vp(Np,p)
    cands=byorder.get((p,Pp,zP))
    if cands is None: return E(n,p,cs) and Dm(n,p,cs,3) and D3(n,p,cs)
    if not Dm(n,p,cs,3): return False
    Neq=sum(s for s in cs if vp(s,p)==1)
    if Neq%Np: return False
    target=Neq//Np
    us=[u for u in divisors(p-1) if idx%u==0]
    S=sum(Fraction(s,p**vp(s,p)) for s in cs); K=S.numerator//idx
    M=n//Np; cand=[s for s in cs if M%s==0 and s<=Pp]
    cand.remove(1)
    start=[0]*(a+1); start[0]=1; reach={(1,tuple(start))}
    for s in cand:
        c=vp(s,p); new=set()
        for cnt_,vec in reach:
            if cnt_+1>K: continue
            v=list(vec); v[c]+=s
            if sum(v)>Pp: continue
            new.add((cnt_+1,tuple(v)))
        reach|=new
    for d in cands:
        r={0}
        for c in d['cM']: r={x+c*u-1 for x in r for u in (us if p>2 else [1]) if x+c*u-1<=target}
        if target in r and (K,d['vec']) in reach: return True
    return False
conf=Counter(); fp=[]; fn=[]
for n,i,tr,cs in rows:
    for p,normal,_ in tr:
        d=EP(n,p,cs); conf[(normal,d)]+=1
        if d and not normal: fp.append((n,i,p))
        if normal and not d: fn.append((n,i,p))
print("coupled E+D3 (+D1..3):",dict(conf)," FP:",len(fp)," FN:",len(fn))
print(Counter(n for n,_,_ in fp)); print(Counter(p for _,_,p in fp))
