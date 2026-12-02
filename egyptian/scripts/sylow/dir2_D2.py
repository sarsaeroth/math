exec(open("dir2_criterion.py").read().split("conf=Counter()")[0])
from fractions import Fraction
def vp(x,p):
    v=0
    while x%p==0: x//=p; v+=1
    return v
def D2(n,p,cs):
    Pp=p**vp(n,p); idx=n//Pp
    S=sum(Fraction(s, p**vp(s,p)) for s in cs)
    if S.denominator!=1 or S.numerator%idx: return False
    K=S.numerator//idx
    Np=sum(s for s in cs if s%p); M=n//Np
    cand=[s for s in cs if M%s==0 and s<=Pp]
    if 1 not in cand: return False
    cand.remove(1)                       # identity class forced
    reach={(1,1)}                        # (count, sum)
    for s in cand:
        reach |= {(c+1,t+s) for c,t in reach if c+1<=K and t+s<=Pp}
    return (K,Pp) in reach
conf=Counter(); bad=[]
for n,i,tr,cs in rows:
    for p,normal,_ in tr:
        d=D2(n,p,cs); conf[(normal,d)]+=1
        if d!=normal: bad.append((n,i,p))
print("confusion (normal, D2):",dict(conf)); print("mismatches:",len(bad),bad[:15])
