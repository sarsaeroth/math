import sympy as sp
p=sp.symbols('p'); x=p**2
def poch(y,base,n): return sp.prod([1-y*base**i for i in range(n)]) if n>0 else sp.Integer(1)
def qb(n,k): return sp.cancel(poch(x,x,n)/(poch(x,x,k)*poch(x,x,n-k)))
def B(j,w): return sp.cancel(sum(qb(j,n)*x**(n*(n+1)//2)/poch(w,x,n) for n in range(j+1))/poch(x**2,x**2,j))
def alpha(n,beta,a):
    s=sum(poch(a,x,n+j)*(-1)**(n-j)*x**((n-j)*(n-j-1)//2)*beta(j)/poch(x,x,n-j) for j in range(n+1))
    return sp.factor(sp.cancel((1-a*x**(2*n))/(1-a)*s))
for name,w in (('W22',-p**3),('W02',-p)):
    print(name,[alpha(n,lambda j,w=w:B(j,w),x) for n in range(6)],flush=True)
