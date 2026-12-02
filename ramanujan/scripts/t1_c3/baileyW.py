import sympy as sp
x=sp.symbols('x')
def poch(y,base,n): return sp.prod([1-y*base**i for i in range(n)]) if n>0 else sp.Integer(1)
def qb(n,k): return sp.cancel(poch(x,x,n)/(poch(x,x,k)*poch(x,x,n-k)))
def tau(p): return sum(qb(p,k)*x**((3*k*k-k)//2)/poch(x,x**2,k) for k in range(p+1))
def beta(p): return tau(p)/poch(x,x,p)
def alpha1(n):  # a=1 inversion
    if n==0: return sp.cancel(beta(0))
    s=sum(poch(x,x,n+j-1)*(-1)**(n-j)*x**((n-j)*(n-j-1)//2)*beta(j)/poch(x,x,n-j) for j in range(n+1))
    return sp.factor(sp.cancel((1-x**(2*n))*s))
for n in range(6): print(n, alpha1(n))
