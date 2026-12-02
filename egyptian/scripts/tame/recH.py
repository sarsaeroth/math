# Independent check: F (class equation of G(e,d) x C_m) determines H = m*G via the
# generalized reconstruction (ratios rho_pi = N_pi/n, A'-test at v_q|G'|, t/S(k) test at 2).
import sys
from math import gcd
from fractions import Fraction
from collections import Counter
from sympy import factorint, divisors

def vp(x,p):
    c=0
    while x%p==0: x//=p; c+=1
    return c

def classeq(e,r,m):
    d=1; x=r%e if e>1 else 1
    while x!=1%e: x=x*r%e; d+=1
    if e==1: d=1
    n=e*d*m
    F=Counter()  # denominator -> number of classes
    for i in range(d):
        g=gcd(pow(r,i,e*1)-1,e) if i>0 else e
        if e==1: g=1
        seen=[False]*g
        for j in range(g):
            if seen[j]: continue
            o=0; y=j
            while not seen[y]:
                seen[y]=True; y=y*r%g; o+=1
            size=(e//g)*o
            F[n//size]+=m
    G={dl:(gcd(pow(r,dl)-1,e) if e>1 else 1) for dl in divisors(d)}
    return d,F,{dl:m*G[dl] for dl in G}

def reconstruct(F):
    n=max(F); Z=F[n]; cmin=min(F); d=cmin//Z; E=n//d; Gp=n//cmin
    els=[(n//D, cnt*(n//D)) for D,cnt in F.items()]  # (class size, #elements)
    primes=sorted(factorint(E)) if E>1 else []
    def rho(pi):
        return Fraction(sum(ne for s,ne in els if all(s%p for p in pi)), n)
    def vq(fr,q): return vp(fr.numerator,q)-vp(fr.denominator,q)
    types={}
    for q in primes:
        if q==2: continue
        A=vp(E,q); c=vp(Gp,q)
        Ap=Fraction(sum(ne for s,ne in els if vp(s,q)>=c), n)
        if Ap>=1-Fraction(1,q):
            types[q]=('m1',A,1,c,0)          # m_q=1, k=c
        else:
            mq=int(1/(1-Ap)); a=c
            x=-vq(rho([p for p in primes if p>q]),q)
            y=-vq(rho([p for p in primes if p>=q]),q)
            ks=[k for k in range(a) if k+max(k,x)==y]
            assert len(ks)==1,(q,ks)
            types[q]=('gen',A,mq,ks[0],a)
    def Gq(q,dl):  # actual G_q(dl) for odd q with m_q>1 (needs a)
        _,A,mq,k,a=types[q]
        return 1 if dl%mq else q**(a-k+min(vp(dl,q),k))
    def Hq(q,dl):
        kind,A,mq,k,a=types[q]
        if kind=='m1': return q**(A-k+min(vp(dl,q),k))
        return q**(A-a)*Gq(q,dl)
    if 2 in primes:
        A=vp(E,2); t=vp(Gp,2)
        r2=rho([2])
        def S(k):
            tot=Fraction(0)
            for i in range(0,d,2**k):
                h=Fraction(1)
                for q,(kind,_,mq,kk,a) in types.items():
                    if kind=='gen' and mq%2==0 and i%mq==0:
                        h/=Gq(q,i if i else d)
                tot+=h
            return tot/d
        ks=[k for k in range(vp(d,2)+1) if Fraction(1,2**t)*S(k)==r2]
        assert len(ks)==1,ks
        k=ks[0]
        if t==k: H2=lambda dl: 2**(A-k+min(vp(dl,2),k))
        else:
            a=t+1; H2=lambda dl: 2**(A-a+1) if dl%2 else 2**(A-k+min(vp(dl,2),k))
    H={}
    for dl in divisors(d):
        h=1
        for q in primes:
            h*= H2(dl) if q==2 else Hq(q,dl)
        H[dl]=h
    return d,H

N=int(sys.argv[1]); cnt=0; seen=set()
for e in range(1,N+1):
    for r in range(1,max(e,2)):
        if gcd(r,e)!=1: continue
        d0=1; x=r%e
        while e>1 and x!=1: x=x*r%e; d0+=1
        for m in range(1,N//(e*d0)+1):
            key=(e,m,tuple(gcd(pow(r,dl)-1,e) for dl in divisors(d0)))
            if key in seen: continue
            seen.add(key)
            d,F,H=classeq(e,r,m)
            d2,H2=reconstruct(F)
            assert d2==d and H2==H,(e,r,m,H,H2)
            cnt+=1
print("ok",cnt)
