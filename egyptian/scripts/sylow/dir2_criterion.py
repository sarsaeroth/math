import re
from collections import defaultdict, Counter
rows=[]
txt=open('dir2_criterion.txt').read().replace('\\\n','')
for l in txt.splitlines():
    m=re.match(r'(\d+) (\d+) \[ (.*) \] (\w+) \[ (.*) \]$',l.strip())
    if not m: continue
    n,i=int(m.group(1)),int(m.group(2))
    trip=re.findall(r'\[ (\d+), (\w+), (\d+) \]',m.group(3))
    cs=[int(x) for x in m.group(5).split(',')]
    rows.append((n,i,[(int(p),nm=='true',int(c)) for p,nm,c in trip],cs))
conf=Counter(); bad=[]; sanity=0
for n,i,tr,cs in rows:
    for p,normal,cen in tr:
        Np=sum(s for s in cs if s%p)
        c1 = n % Np == 0
        if normal and Np!=cen: sanity+=1
        conf[(normal,c1)]+=1
        if c1 and not normal: bad.append((n,i,p,Np))
print("groups:",len(rows)," sanity (normal => N_p=|C_G(P)|) failures:",sanity)
print("confusion (normal, N_p | n):",dict(conf))
print("non-normal with N_p | n:",len(bad), bad[:15])
