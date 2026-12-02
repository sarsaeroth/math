import sympy as sp
q=sp.symbols('q'); Q=q**2
def poch(y,base,n): return sp.prod([1-y*base**i for i in range(n)]) if n>0 else sp.Integer(1)
def ppos(y,base,n): return sp.prod([1+y*base**i for i in range(n)]) if n>0 else sp.Integer(1)
def beta(p):
    return sp.cancel(sum(q**(k*k-k)*(1+Q**p-Q**k)/(poch(Q,Q,k)*poch(q,Q,k)*poch(Q,Q,p-k)) for k in range(p+1))/ppos(Q,Q,p))
B=[beta(p) for p in range(7)]
def alpha1(n):
    if n==0: return B[0]
    s=sum(poch(Q,Q,n+j-1)*(-1)**(n-j)*Q**((n-j)*(n-j-1)//2)*B[j]/poch(Q,Q,n-j) for j in range(n+1))
    return sp.factor(sp.cancel((1-Q**(2*n))*s))
for n in range(7): print(n, alpha1(n))
