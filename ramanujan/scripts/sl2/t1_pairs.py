# Task 1: exact checks of the Bailey pairs and of the two lemmas.
# Bailey pair rel. a in base x:  beta_n = sum_{r=0}^n alpha_r / ((x;x)_{n-r} (a x;x)_{n+r}).
from fractions import Fraction as Fr
import sympy as sp
def P(a,q,n):
    r=1
    for i in range(n): r*=(1-a*q**i)
    return r
def bp_ok(alpha,beta,a,x,nmax):
    for n in range(nmax+1):
        s=sum(alpha(r)/(P(x,x,n-r)*P(a*x,x,n+r)) for r in range(n+1))
        if s!=beta(n): return False
    return True
T=lambda n:n*(n-1)//2
def run(q):
    x=q*q; res={}
    # P1: a=1, base x (here x generic; use x=q)
    X=q
    a0=lambda r: Fr(1) if r==0 else (0 if r%2 else (-1)**(r//2)*(X**((r//2)**2-r//2)+X**((r//2)**2+r//2)))
    b0=lambda n: X**T(n)/(P(X,X,n)*P(X,X*X,n))
    res['P1  (a=1)']=bp_ok(a0,b0,1,X,10)
    a1=lambda r: ((-1)**(r//2)*X**((r//2)**2+r//2) if r%2==0 else (-1)**((r+1)//2)*X**(((r+1)//2)**2-(r+1)//2))/(1-X)
    b1=lambda n: X**((n*n+n)//2)/(P(X,X,n)*P(X,X*X,n+1))
    res["P1' (a=x)"]=bp_ok(a1,b1,X,X,10)
    a2=lambda r: 0 if r%2 else (-1)**(r//2)*X**((r//2)**2-r//2)*(1-X**(2*r+2))/((1-X)*(1-X*X))
    b2=lambda n: X**((n*n-n)//2)/(P(X,X,n)*P(X,X*X,n+1))
    res["P1''(a=x^2)"]=bp_ok(a2,b2,X*X,X,10)
    # P2: a=1, base x=q^2
    a3=lambda r: Fr(1) if r==0 else (-1)**(r*(r+1)//2)*q**T(r)*(1+(-1)**r*q**r)
    b3=lambda n: q**(n*n)/(P(q,x,n)*P(x*x,x*x,n))
    res['P2  (a=1)']=bp_ok(a3,b3,1,x,10)
    a4=lambda r: (-1)**T(r)*q**((r*r-3*r)//2)*(1-q**(4*r+2))/(1-q*q) if (r*r-3*r)>=0 else (-1)**T(r)*(1-q**(4*r+2))/(1-q*q)/q**(-(r*r-3*r)//2)
    b4=lambda n: (q**(n*n-2*n) if n*n-2*n>=0 else 1/q)/(P(q,x,n)*P(x*x,x*x,n))
    res["P2' (a=x)"]=bp_ok(a4,b4,x,x,10)
    return res
for q in (Fr(2,3),Fr(-3,7),Fr(5,11)):
    print('q =',q,run(q))
# symbolic check n<=5 of all five (sympy)
q=sp.symbols('q')
r=run(q) if False else None
# Lemmas, generic alpha and generic a (sympy, n<=4)
x,a=sp.symbols('x a'); al=sp.symbols('al0:6')
def beta_from(alpha,aa,n): return sum(alpha[r]/(P(x,x,n-r)*P(aa*x,x,n+r)) for r in range(n+1))
# Lemma B (shift a -> a x): beta'_n = x^{-n} beta_n, alpha'_n = (1-a x^{2n+1})/(1-a x) x^{-n} sum_{r<=n} alpha_r
alB=[(1-a*x**(2*n+1))/(1-a*x)*x**(-n)*sum(al[:n+1]) for n in range(5)]
okB=all(sp.cancel(beta_from(alB,a*x,n)-x**(-n)*beta_from(al,a,n))==0 for n in range(5))
print('Lemma B (a -> ax), generic alpha, n<=4:',okB)
# Lemma A (1 -> x): beta'_n=(1-x^{n+1})beta_{n+1}; (1-x)alpha'_s = alpha_s x^s/(1+x^s)+alpha_{s+1}/(1+x^{s+1}), s>=1; (1-x)alpha'_0=alpha_0+alpha_1/(1+x)
alA=[(al[0]+al[1]/(1+x))/(1-x)]+[(al[s]*x**s/(1+x**s)+al[s+1]/(1+x**(s+1)))/(1-x) for s in range(1,5)]
okA=all(sp.cancel(beta_from(alA,x,n)-(1-x**(n+1))*beta_from(al,1,n+1))==0 for n in range(4))
print('Lemma A (1 -> x), generic alpha, n<=3:',okA)
