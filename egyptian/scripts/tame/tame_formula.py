# Predicted class equation (sorted centralizer orders) of the tame group G(e,f,h) over Q_p:
# coset sigma^i <tau>: orbits of x -> p*x on Z/g_i, g_i = gcd(p^i - 1, e); orbit size o -> centralizer f*g_i/o.
from math import gcd
import sys, json
def orbits(r, g):
    seen=[False]*g; out=[]
    for j in range(g):
        if not seen[j]:
            o=0; x=j
            while not seen[x]: seen[x]=True; x=(x*r)%g; o+=1
            out.append(o)
    return out
def tame(p, e, f):
    cs=[]
    for i in range(f):
        g = e if i==0 else gcd(pow(p,i,e*e*p+1)-1, e) if False else gcd(p**i-1, e)
        for o in orbits(p%g if g>1 else 0, g):
            cs.append(f*g//o)
    return sorted(cs)
def ordmod(p,e):
    if e==1: return 1
    d=1; x=p%e
    while x!=1: x=x*p%e; d+=1
    return d
if __name__=="__main__":
    cases=[]
    for p in [2,3,5,7]:
        for e in range(2,40):
            if e%p==0: continue
            d=ordmod(p,e)
            for f in [d,2*d,3*d]:
                if e*f>600: continue
                # all valid h mod e: e | h(p-1)
                hs=[h for h in range(e) if (h*(p-1))%e==0]
                cases.append(dict(p=p,e=e,f=f,hs=hs,pred=tame(p,e,f)))
    json.dump(cases,open("cases.json","w"))
    print(len(cases),"cases")
