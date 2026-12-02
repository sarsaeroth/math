exec(open("dir2_Dm.py").read().split("\nfor M in")[0])
import re
from itertools import product
from sympy import divisors
# per (p, |P|, |Z(P)|): list of tuples of c_M = |C_P(M)|/|Z(P)| over maximal subgroups M
Pdata=defaultdict(list)
for l in open('dir2_maxcent.txt').read().replace('\\\n','').splitlines():
    m=re.match(r'(\d+) (\d+) (\d+) (\d+) \[ ?(.*?) ?\]$',l.strip())
    if not m: continue
    p,k,z=int(m.group(1)),int(m.group(2)),int(m.group(4))
    cs=[int(x) for x in m.group(5).split(',')] if m.group(5).strip() else []
    Pdata[(p,p**k,z)].append(tuple(c//z for c in cs))
def E(n,p,cs):
    Pp=p**vp(n,p); Np=sum(s for s in cs if s%p); zP=p**vp(Np,p)
    Neq=sum(s for s in cs if vp(s,p)==1)
    if Neq%Np: return False
    target=Neq//Np
    cands=Pdata.get((p,Pp,zP))
    if cands is None: return True
    us=[u for u in divisors(p-1) if (n//Pp)%u==0]
    for cM in cands:
        if p==2:
            if sum(c-1 for c in cM)==target: return True
        else:
            # choose u_M per maximal subgroup; DP over achievable sums
            reach={0}
            for c in cM:
                reach={r+c*u-1 for r in reach for u in us if r+c*u-1<=target}
            if target in reach: return True
    return False
conf=Counter(); bad=[]
for n,i,tr,cs in rows:
    for p,normal,_ in tr:
        d=E(n,p,cs); conf[(normal,d)]+=1
        if normal and not d: bad.append(('FALSE NEG',n,i,p))
        if d and not normal: pass
print("E alone:",dict(conf)," false negatives:",[b for b in bad][:5])
conf=Counter(); fp=[]
for n,i,tr,cs in rows:
    for p,normal,_ in tr:
        d=E(n,p,cs) and Dm(n,p,cs,3) and D3(n,p,cs); conf[(normal,d)]+=1
        if d and not normal: fp.append((n,i,p))
print("E + D1..3 + D3:",dict(conf)," false positives:",len(fp),fp[:15])
