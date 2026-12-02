import sympy as sp
q=sp.symbols('q'); Q=q**2
def poch(x,base,n): return sp.prod([1-x*base**i for i in range(n)]) if n>0 else sp.Integer(1)
def qb(n,k):
    if k<0 or k>n: return sp.Integer(0)
    return sp.cancel(poch(q,q,n)/(poch(q,q,k)*poch(q,q,n-k)))
def P(c): return sum(qb(c,2*l)*q**(3*l*l-2*c*l) for l in range(0,c//2+1))
def R(c): return sum(qb(c,2*l+1)*q**(3*l*l+3*l+1-c*(2*l+1)) for l in range(0,(c-1)//2+1))
a=Q
def alpha(beta,n):
    s=sum(poch(a,Q,n+j)*(-1)**(n-j)*Q**((n-j)*(n-j-1)//2)*beta(j)/poch(Q,Q,n-j) for j in range(n+1))
    return sp.factor(sp.cancel((1-a*Q**(2*n))/(1-a)*s))
for name,F in (('U',P),('V',R)):
    beta=lambda j,F=F: F(2*j+1)/poch(Q,Q,j)
    for n in range(0,6):
        print(name,n,alpha(beta,n))
