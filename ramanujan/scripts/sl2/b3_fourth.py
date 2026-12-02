# (B3,T1): the fourth member.  Claims (exact series checks):
#  (i)  W_{0,-2}(p) = (-p;p)_inf (Theta_2(p)+Theta_3(p)) / (p^4;p^4)_inf
#  (ii) f_{(-2,2,-1)}(q) - f_{(2,-2,1)}(q) = p^{-1} * odd part of g_3(p),  g_3 = (-p;p^2)^3 (p^3;p^3)/(p^4;p^4),  q=p^2
#  (iii) double sum  sum_{j>=k} (-1)^k x^{j^2+k^2} p^{k^2-2k} / ((x)_{j-k} (x^2;x^2)_k (-p;x)_k) = Theta_3(p)/(x;x)_inf,  x=p^2
import qs, sys
from qs import *
NQ=int(sys.argv[1]) if len(sys.argv)>1 else 70
# ---- (ii) brute force in q
qs.N=NQ
def brute(b):
    out=zero(); R=int(2.2*NQ**0.5)+6
    I1=[ipoch(1,1,n) for n in range(2*R)]; I2=[ipoch(2,2,n) for n in range(R)]
    for n1 in range(R):
        for n2 in range(R):
            t12=mul(I2[n1],I2[n2])
            for n3 in range(2*R):
                e=2*n1*n1+2*n2*n2+n3*n3-2*n1*n2-2*n2*n3+b[0]*n1+b[1]*n2+b[2]*n3
                assert e>=0,(n1,n2,n3,e)
                if e>=NQ: continue
                out+=shift(mul(t12,I1[n3]),e)
    return out
fm=brute((-2,2,-1)); fp=brute((2,-2,1))
# ---- products in p
qs.N=2*NQ+2
def Th(a): return theta(lambda n:(9*n*n-(9-2*a)*n)//2, lambda n:(-1)**n)
pre=mul(mul(mul(poch(1,2,sign=+1),poch(1,2,sign=+1)),poch(1,2,sign=+1)),ipoch(4,4))
g={a:mul(pre,Th(a)) for a in (1,2,3,4)}
odd=lambda s:[s[2*n+1] for n in range(NQ)]
print('(ii) f_(-2,2,-1) - f_(2,-2,1) = p^-1 odd(g_3) to q^%d:'%(NQ-1), all(fm[n]-fp[n]==odd(g[3])[n] for n in range(NQ)))
print('     control: f_(2,-2,1) = p^-1 odd(g_2):', all(fp[n]==odd(g[2])[n] for n in range(NQ)))
print('     f_(-2,2,-1) = p^-1 odd(g_2+g_3):', all(fm[n]==odd(g[2])[n]+odd(g[3])[n] for n in range(NQ)))
# ---- (i) W_{0,-2} in p  (exponent k^2+2j^2-2j >= 0)
Np=qs.N; R=int(Np**0.5)+3
def W(a,b):
    out=zero()
    for k in range(R):
        for j in range(R):
            e=k*k+2*j*j+a*k+b*j
            if e>=Np or e<0: continue
            out+=shift(mul(mul(poch(2,2,k+j,sign=+1),ipoch(4,4,k)),ipoch(4,4,j)),e)
    return out
pr=mul(poch(1,1,sign=+1),ipoch(4,4))
print('(i) W_{0,-2} = (-p;p)(Th2+Th3)/(p^4;p^4) to p^%d:'%(Np-1), eq(W(0,-2),mul(pr,Th(2)+Th(3))))
print('    control W_{0,2} = (-p;p)Th2/(p^4;p^4):', eq(W(0,2),mul(pr,Th(2))))
# ---- (iii)
out=zero()
for j in range(R):
    for k in range(j+1):
        e=2*j*j+2*k*k+k*k-2*k
        if e>=Np: continue
        out+=(-1)**k*shift(mul(mul(ipoch(2,2,j-k),ipoch(4,4,k)),ipoch(1,2,k,sign=+1)),e)
print('(iii) double sum = Theta_3(p)/(x;x):', eq(out,mul(ipoch(2,2),Th(3))))
