from fractions import Fraction as Fr
from math import gcd
N=12
f1={1:-2,2:7,3:-2,4:-3,6:-1,12:1}
f2={1:1,2:-2,3:-3,4:3,6:2,12:-1}
def newman(r):
    s=sum(r.values()); a=sum(d*e for d,e in r.items()); b=sum((N//d)*e for d,e in r.items())
    return s, a%24, b%24
def order(r,d):  # Ligozat: order at cusp 1/d in terms of local uniformizer
    return Fr(N,24)*sum(Fr(gcd(d,de)**2*e, gcd(d,N//d)*d*de) for de,e in r.items())
def width(d): return N//(d*d) if False else Fr(N, gcd(d*d,N))
cusps=[1,2,3,4,6,12]
for name,r in (('f1',f1),('f2',f2)):
    print(name,'newman',newman(r),'orders',{d:order(r,d) for d in cusps})
# number of inequivalent cusps 1/d for each d: phi(gcd(d,N/d))
from sympy import totient
poles=0
for d in cusps:
    o=min(order(f1,d),order(f2,d),0)
    poles+= -o*totient(gcd(d,N//d))
print('total pole order of g=f1+2f2-3 away from infinity (upper bound):',poles, ' order at infinity of f1,f2:',order(f1,12),order(f2,12))
# check expansions: compute g at infinity to many terms
import numpy as np
L=60
def eta_q(r):  # product prod (q^d;q^d)^{e}, as series (prefactor q^{sum d e/24}=1 here)
    z=np.zeros(L,dtype=object); z[0]=1
    for d,e in r.items():
        for _ in range(abs(e)):
            if e>0:
                for n in range(d,L,d): z[n:]=z[n:]-z[:L-n].copy() if False else z[n:]
                # multiply by (1-q^{dn}) for all n
            pass
    return z
def prodser(r):
    z=np.zeros(L,dtype=object); z[0]=1
    for d,e in r.items():
        for n in range(d,L,d):
            for _ in range(abs(e)):
                if e>0:
                    z=z-np.concatenate([np.zeros(n,dtype=object),z[:L-n]])
                else:
                    for k in range(n,L): z[k]+=z[k-n]
    return z
g=prodser(f1)+2*prodser(f2); g[0]-=3
print('g coefficients nonzero up to q^%d:'%(L-1), [k for k in range(L) if g[k]!=0])
