import sympy as sp
q=sp.symbols('q')
def poch(y,base,n): return sp.prod([1-y*base**i for i in range(n)]) if n>0 else sp.Integer(1)
def qb2(n,k):
    if k<0 or k>n: return sp.Integer(0)
    return sp.cancel(poch(q**2,q**2,n)/(poch(q**2,q**2,k)*poch(q**2,q**2,n-k)))
for n in range(1,7):
    E=sum((-1)**(m%2)*q**(2*m*m-3*m)*qb2(2*n,n+2*m) for m in range(-n,n+1))
    O=sum((-1)**(m%2)*q**(2*m*m-m-1)*qb2(2*n,n+2*m+1) for m in range(-n-1,n+1))
    print(n,'E=',sp.factor(sp.cancel(E)),'  O=',sp.factor(sp.cancel(O)))
