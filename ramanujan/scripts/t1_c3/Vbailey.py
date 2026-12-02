import sympy as sp, pickle, numpy as np
q=sp.symbols('q'); Q=q**2
def poch(y,base,n): return sp.prod([1-y*base**i for i in range(n)]) if n>0 else sp.Integer(1)
def qbQ(n,k): return sp.cancel(poch(Q,Q,n)/(poch(Q,Q,k)*poch(Q,Q,n-k)))
def Tp(p,s): return sum(qbQ(p,k)*q**(k*k+s*k)/poch(q,Q,k) for k in range(p+1))
def gamma(p): return sp.cancel(((1+Q**p)*Tp(p,-1)-Tp(p,1))/poch(Q**2,Q**2,p))
# numeric check of V = (-Q;Q)_inf * sum_p Q^{p^2} gamma_p
Lc=60
ser=0
for p in range(0,6):
    ser+=Q**(p*p)*gamma(p)
mQ=sp.prod([1+Q**i for i in range(1,Lc//2+1)])
s=sp.series(mQ*ser,q,0,Lc).removeO()
U,V=pickle.load(open('uv.pkl','rb'))
coeffs=[s.coeff(q,i) for i in range(Lc)]
print('V check to q^%d:'%Lc, coeffs==list(V[:Lc]))
def alpha1(n,beta,B):
    if n==0: return sp.cancel(beta(0))
    s=sum(poch(B,B,n+j-1)*(-1)**(n-j)*B**((n-j)*(n-j-1)//2)*beta(j)/poch(B,B,n-j) for j in range(n+1))
    return sp.factor(sp.cancel((1-B**(2*n))*s))
for n in range(5): print('alpha',n,alpha1(n,gamma,Q))
