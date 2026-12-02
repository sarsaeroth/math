import sympy as sp, itertools
q,N,M=sp.symbols('q N M')
def poch(y,base,n): return sp.prod([1-y*base**i for i in range(n)]) if n>0 else sp.Integer(1)
def qb2(n,k):
    if k<0 or k>n: return sp.Integer(0)
    return sp.cancel(poch(q**2,q**2,n)/(poch(q**2,q**2,k)*poch(q**2,q**2,n-k)))
def lhs(n): return sum((-1)**((r*(r-1)//2)%2)*q**sp.Rational(r*r-3*r,2)*qb2(2*n,n+r) for r in range(-n,n+1))
def rhs(n): return q**(n*n-2*n)*sp.prod([1+q**(2*i+1) for i in range(n)])
print('V base identity n<=10:',all(sp.expand(sp.cancel(lhs(n)-rhs(n)))==0 for n in range(11)))
