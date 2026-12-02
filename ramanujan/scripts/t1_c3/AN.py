import sympy as sp
q=sp.symbols('q')
def qb(n,k):
    if k<0 or k>n: return 0
    num=sp.prod([1-q**(n-i) for i in range(k)]); den=sp.prod([1-q**(i+1) for i in range(k)])
    return sp.cancel(num/den)
for N in range(0,6):
    M=2*N+1
    A=sum(qb(M,k)*q**sp.Rational(((M-k)**2-1),2)*q**sp.Rational(k*k,4) for k in range(0,M+1,2))
    B=sum(qb(M,k)*q**sp.Rational((M-k)**2,2)*q**sp.Rational(k*k-1,4) for k in range(1,M+1,2))
    A=sp.expand(A); B=sp.expand(B)
    print(N,'A:',sp.factor(A)); print(N,'B:',sp.factor(B))
