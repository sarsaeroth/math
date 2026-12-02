import sympy as sp
q=sp.symbols('q')
def poch(y,base,n): return sp.prod([1-y*base**i for i in range(n)]) if n>0 else sp.Integer(1)
def qb2(n,k):
    if k<0 or k>n: return sp.Integer(0)
    return sp.cancel(poch(q**2,q**2,n)/(poch(q**2,q**2,k)*poch(q**2,q**2,n-k)))
def P(N): return sum(qb2(N,2*l)*q**(6*l*l-4*N*l) for l in range(N//2+1))
def R(N): return sum(qb2(N,2*l+1)*q**(6*l*l+6*l+2-2*N*(2*l+1)) for l in range((N-1)//2+1)) if N>0 else sp.Integer(0)
def alpha1(n,beta):
    if n==0: return sp.cancel(beta(0))
    s=sum(poch(q,q,n+j-1)*(-1)**(n-j)*q**((n-j)*(n-j-1)//2)*beta(j)/poch(q,q,n-j) for j in range(n+1))
    return sp.factor(sp.cancel((1-q**(2*n))*s))
for name,F in (('U',P),('V',R)):
    beta=lambda N,F=F: F(N)/poch(q,q,N)
    print(name,[alpha1(n,beta) for n in range(7)])
