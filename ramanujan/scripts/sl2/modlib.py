# high-precision evaluation of the (C3,T1) and (B3,T1) functions via their PROVED closed formulas
from mpmath import mp, mpf, mpc, exp, pi, sqrt, matrix
mp.dps=40
def e(z): return exp(2j*pi*z)
def qp(a,q,sign=-1):
    """prod_{n>=0} (1 + sign*a q^n)"""
    r=mpc(1); t=mpc(a); n=0
    while abs(t)>mpf(10)**(-mp.dps-5) and n<5000:
        r*=(1+sign*t); t*=q; n+=1
    return r
def Theta(a,P):
    """sum_n (-1)^n P^{(9n^2-(9-2a)n)/2}"""
    s=mpc(0)
    for n in range(-60,61):
        ex=(9*n*n-(9-2*a)*n)//2
        if ex>400: continue
        s+=(-1)**n*P**ex
    return s
from fractions import Fraction as Fr
mu={c:Fr((9-2*c)**2-3,72) for c in (1,2,3,4)}
def chi(c,tau):
    q=e(tau); return e(mu[c]*mpf(1)*tau*1.0 if False else tau*mpf(mu[c].numerator)/mu[c].denominator)*Theta(c,q)/qp(q,q)
# (C3,T1):  f = [ q^s (-q;q^2)^3 Theta_a(q^4) + 2 q^s' (-q^2;q^2)^3 Theta_a'(-q) ] / (q;q)
C3={4:dict(b=(0,0,0),s=0,ap=1,sp=1,C=Fr(-1,9)),
    3:dict(b=(0,-1,2),s=0,ap=3,sp=0,C=Fr(1,3)),
    2:dict(b=(-1,1,0),s=1,ap=4,sp=0,C=Fr(2,9)),
    1:dict(b=(1,-1,2),s=2,ap=2,sp=0,C=Fr(5,9))}
def FC(a,tau):
    d=C3[a]; q=e(tau)
    A=q**d['s']*qp(q,q*q,+1)**3*Theta(a,q**4)
    B=2*q**d['sp']*qp(q*q,q*q,+1)**3*Theta(d['ap'],-q)
    return e(tau*mpf(d['C'].numerator)/d['C'].denominator)*(A+B)/qp(q,q)
# (B3,T1): g_c(p) = (-p;p^2)^3 Theta_c(p)/(p^4;p^4);  Y_c(u) = p^{-lam_c} g_c(p), p=e(u)
lam={c:Fr(7,24)-Fr((9-2*c)**2,72) for c in (1,2,3,4)}
def g(c,p): return qp(p,p*p,+1)**3*Theta(c,p)/qp(p**4,p**4)
def Y(c,u):
    return e(-u*mpf(lam[c].numerator)/lam[c].denominator)*g(c,e(u))
def piece(c,par,u):
    """p^{-lam} * (part of g_c(p) with p-exponent = par mod 2), p=e(u)"""
    p=e(u); ph=e(-u*mpf(lam[c].numerator)/lam[c].denominator)
    return ph*(g(c,p)+(-1)**par*g(c,-p))/2
def piece4(c,j,u):
    """p^{-lam} * (part of g_c(p) with p-exponent = j mod 4)"""
    p=e(u); ph=e(-u*mpf(lam[c].numerator)/lam[c].denominator)
    return ph*sum((1j)**(-j*k)*g(c,(1j)**k*p) for k in range(4))/4
def lstsq(funcs,target,taus):
    A=matrix(len(taus),len(funcs)); b=matrix(len(taus),1)
    for i,t in enumerate(taus):
        for j,f in enumerate(funcs): A[i,j]=f(t)
        b[i]=target(t)
    import mpmath
    x=mpmath.lu_solve(A,b)
    res=mpmath.norm(A*x-b)
    return x,res
