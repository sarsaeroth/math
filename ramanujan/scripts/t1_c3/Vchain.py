import sympy as sp
q=sp.symbols('q'); Q=q**2
def poch(y,base,n): return sp.prod([1-y*base**i for i in range(n)]) if n>0 else sp.Integer(1)
def ppos(y,base,n): return sp.prod([1+y*base**i for i in range(n)]) if n>0 else sp.Integer(1)
def betaV(p): return sum(q**(k*k-k)*(1+Q**p-Q**k)/(poch(Q,Q,k)*poch(q,Q,k)*poch(Q,Q,p-k)) for k in range(p+1))/ppos(Q,Q,p)
def bstar(k): return q**(k*k-2*k)/(poch(q,Q,k)*poch(Q**2,Q**2,k))
def chain(p): return sum(Q**(k*k)*bstar(k)/poch(Q,Q,p-k) for k in range(p+1))
print('beta^V == chain(beta*) for p<=7:', all(sp.cancel(betaV(p)-chain(p))==0 for p in range(5)))
# S(n) via (Ba): sum_j (p^-n)_j (p^{n+1})_j q^{j^2}/((q;p)_j (p^2;p^2)_j) == (-1)^{C(n+1,2)} q^{-n(n+1)/2}
P=Q
def S(n): return sp.cancel(sum(poch(P**(-n),P,j)*poch(P**(n+1),P,j)*q**(j*j)/(poch(q,P,j)*poch(P**2,P**2,j)) for j in range(n+1)))
print('(Ba) monomial S(n) n<=8:', all(sp.cancel(S(n)-(-1)**((n*(n+1)//2)%2)*q**(-n*(n+1)//2))==0 for n in range(7)))
