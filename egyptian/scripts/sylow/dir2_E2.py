exec(open("dir2_EP.py").read().split("\nconf=Counter(); fp=[]")[0])
import re
idx4={}
for l in open('dir2_idx4.txt').read().replace('\\\n','').splitlines():
    m=re.match(r'(\d+) (-?\d+) \[ ?(.*?) ?\] \[ ?(.*?) ?\]',l.strip())
    i=int(m.group(1)); B=int(m.group(2))
    kle=[int(x) for x in m.group(3).split(',')] if m.group(3).strip() else []
    idx4[i]=(B,kle)
def E2ok(n,p,cs):
    # only applies to p=2, |P|=64, |Z(P)|=4, |G:P| odd multiple of 3 or not
    Pp=p**vp(n,p); Np=sum(s for s in cs if s%p); zP=p**vp(Np,p)
    if not (p==2 and Pp==64 and zP==4): return EP(n,p,cs)
    if not EP(n,p,cs): return False
    idx=n//Pp
    Neq2=sum(s for s in cs if vp(s,p)==1); Neq4=sum(s for s in cs if vp(s,p)==2)
    if Neq2%Np or Neq4%Np: return False
    t2=Neq2//Np; t4=Neq4//Np
    # D3 reach set for this n (reuse EP internals): recompute quickly
    S=sum(Fraction(s,p**vp(s,p)) for s in cs); K=S.numerator//idx
    Mx=n//Np; cand=[s for s in cs if Mx%s==0 and s<=Pp]; cand.remove(1)
    a=vp(n,p); start=[0]*(a+1); start[0]=1; reach={(1,tuple(start))}
    for s in cand:
        c=vp(s,p); new=set()
        for cnt_,vec in reach:
            if cnt_+1>K: continue
            v=list(vec); v[c]+=s
            if sum(v)>Pp: continue
            new.add((cnt_+1,tuple(v)))
        reach|=new
    for (pp,k,i),d in Pinfo.items():
        if pp!=2 or k!=6 or d['z']!=4: continue
        if sum(c-1 for c in d['cM'])!=t2: continue
        if (K,d['vec']) not in reach: continue
        B,kle=idx4[i]
        sums={0}
        if idx%3==0:
            for w in kle: sums|={x+w for x in sums}
        if any(B+x==t4 for x in sums): return True
    return False
conf=Counter(); fp=[]; fn=[]
for n,i,tr,cs in rows:
    for p,normal,_ in tr:
        d=E2ok(n,p,cs); conf[(normal,d)]+=1
        if d and not normal: fp.append((n,i,p))
        if normal and not d: fn.append((n,i,p))
print("E2 (index-p^2 Moebius) + all previous:",dict(conf)," FP:",len(fp)," FN:",len(fn), fn[:5])
