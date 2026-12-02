# Unified (C3,T1) theorem, all four b: brute-force triple sum vs
#   f_b = [ q^s (-q;q^2)^3 Theta_a(q^4) + 2 q^s' (-q^2;q^2)^3 Theta_a'(-q) ] / (q;q)_inf
import qs, sys
from qs import *
qs.N=int(sys.argv[1]) if len(sys.argv)>1 else 100
N=qs.N
IQ={}
def iq(n,d=1):
    if (n,d) not in IQ: IQ[(n,d)]=ipoch(d,d,n)
    return IQ[(n,d)]
def brute(b):
    out=zero(); R=int(3*N**0.5)+6
    for n3 in range(R):
        for n2 in range(R):
            t=mul(iq(n2),iq(n3,2))
            for n1 in range(R):
                e=n1*n1+n2*n2+2*n3*n3-n1*n2-2*n2*n3+b[0]*n1+b[1]*n2+b[2]*n3
                assert e>=0
                if e>=N: continue
                out+=shift(mul(t,iq(n1)),e)
    return out
def Th(a,p=1,neg=False):
    if neg: return theta(lambda n:(9*n*n-(9-2*a)*n)//2, lambda n:(-1)**(n+(9*n*n-(9-2*a)*n)//2))
    return theta(lambda n:p*(9*n*n-(9-2*a)*n)//2, lambda n:(-1)**n)
def cube(f): return mul(f,mul(f,f))
A3=cube(poch(1,2,sign=+1)); B3=cube(poch(2,2,sign=+1)); iq_inf=ipoch(1,1)
tab={4:((0,0,0),0,1,1),3:((0,-1,2),0,3,0),2:((-1,1,0),1,4,0),1:((1,-1,2),2,2,0)}
for a,(b,s,ap,sp) in tab.items():
    rhs=mul(iq_inf, shift(mul(A3,Th(a,4)),s)+2*shift(mul(B3,Th(ap,neg=True)),sp))
    print('a=%d b=%s  a\'=%d : matches brute force to q^%d:'%(a,b,ap,N-1), eq(brute(b),rhs))
