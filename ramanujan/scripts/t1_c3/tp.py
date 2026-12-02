import sympy as sp
q=sp.symbols('q')
def poch(x,base,n): return sp.prod([1-x*base**i for i in range(n)]) if n>0 else sp.Integer(1)
def qb(n,k): return sp.cancel(poch(q,q,n)/(poch(q,q,k)*poch(q,q,n-k)))
for p in range(0,7):
    t=sum(qb(p,n)*(-1)**n*q**(n*n)/poch(q,q**2,n) for n in range(p+1))
    print(p, sp.factor(sp.cancel(t)))
