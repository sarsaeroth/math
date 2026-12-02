# Tests identities used in the preprint (Lemma "large-prime parametrisation").
import random
from math import gcd
from sympy import factorint, isprime, primerange
def deriv(e): return sum(e//p for p in factorint(e))
def r(e): return pow(deriv(e) % e, -1, e) if e>1 else 0
random.seed(1)
fails=0; cases=0
primes=list(primerange(3,3000))
for _ in range(20000):
    k=random.randint(1,4)
    ps=random.sample(primes[:200]+[2],k)
    f=1
    for p in ps: f*=p
    if f<2: continue
    y=random.choice(primes)
    if f%y==0: continue
    d=f*y; kk=r(d); rf=r(f) if f>1 else 0
    # a = (f k -1)/y integer, 1<=a<f^2, a*(y+f r_f) = -1 mod f^2, k/d = a/f^2 + 1/(f^2 y)
    cases+=1
    if (f*kk-1)%y: fails+=1; continue
    a=(f*kk-1)//y
    ok = 1<=a<f*f and (a*(y+f*rf)+1)%(f*f)==0 and kk*f*f*y == d*(a*y+1)
    if not ok: fails+=1
print("a-identity cases",cases,"failures",fails)
# Lehmer: phi(fy) | fyk-1  <=> y-1 | fk-1 and phi(f) | j y + 1
from sympy import totient
fails=0;cases=0
for _ in range(3000):
    f=random.randint(2,300); y=random.choice(primes[:100])
    if f%y==0: continue
    m=int(totient(f))
    for k in range(1,60):
        cases+=1
        lhs=(f*y*k-1)%(m*(y-1))==0
        rhs=((f*k-1)%(y-1)==0) and ((( (f*k-1)//(y-1))*y+1)%m==0)
        if lhs!=rhs: fails+=1
print("lehmer (a) cases",cases,"failures",fails)
