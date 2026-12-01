# Claim tested: regular CF convergents p/q of delta have small "p-adic compatibility depth"
#   depth(q,p) := max n such that p == q*S_n (mod n!)   [i.e. agree with all W_p to order v_p(n!)]
# comparable to random pairs (P(depth>=n) ~ 1/n!), so depth stays <= ~6 for the first ~1500 convergents.
from mpmath import mp, e1, e, mpf, floor
from math import factorial as fact
mp.dps = 4000
x = e*e1(1)               # Gompertz delta
S=[1]
for k in range(1,40): S.append(S[-1]+(-1)**k*fact(k))
def depth(q,p):
    n=1
    while n<39 and (p-q*S[n]) % fact(n+1)==0: n+=1
    return n
p0,q0,p1,q1=1,0,int(floor(x)),1
y=x; hist={}
maxd=(0,0)
for k in range(1,1500):
    y=1/(y-floor(y)); a=int(floor(y))
    p0,q0,p1,q1=p1,q1,a*p1+p0,a*q1+q0
    d=depth(q1,p1); hist[d]=hist.get(d,0)+1
    if d>maxd[0]: maxd=(d,k)
print("depth histogram:",dict(sorted(hist.items())),"max depth",maxd, "digits of q at end:",len(str(q1)))
