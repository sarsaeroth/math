exec(open('dir2_criterion.py').read().split("conf=Counter()")[0])
from fractions import Fraction
def vp(x,p):
    v=0
    while x%p==0: x//=p; v+=1
    return v
conf=Counter(); bad=[]
for n,i,tr,cs in rows:
    for p,normal,_ in tr:
        Pp=p**vp(n,p); idx=n//Pp
        S=sum(Fraction(s, p**vp(s,p)) for s in cs)   # each class contributes s elements with 1/p^v  -> s/p^v
        D = (S.denominator==1 and S.numerator % idx == 0)
        conf[(normal,D)]+=1
        if D!=normal: bad.append((n,i,p,str(S),idx))
print("confusion (normal, D):",dict(conf))
print("mismatches:",len(bad),bad[:12])
