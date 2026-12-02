# Bailey inversion of beta_n = (1/(q;q)_n) sum_k [n,k]_{q^2} p^{3k^2-4nk},  q=p^2, relative to a (base q)
from sympy import symbols, cancel, factor, Poly, expand, together, simplify
p=symbols('p'); q=p**2
def poch(a,x,n):
    r=1
    for i in range(n): r*=(1-a*x**i)
    return r
def binom(n,k,x):
    if k<0 or k>n: return 0
    return cancel(poch(x,x,n)/(poch(x,x,k)*poch(x,x,n-k)))
def beta(n): return cancel(sum(binom(n,k,q**2)*p**(3*k*k-4*n*k) for k in range(n+1))/poch(q,q,n))
def alpha(n,a,B):
    # alpha_n = (1-a q^{2n})/(1-a) sum_j (-1)^{n-j} q^{C(n-j,2)} (a;q)_{n+j}/(q;q)_{n-j} * ... standard inversion
    s=0
    for j in range(n+1):
        s+=(-1)**(n-j)*q**((n-j)*(n-j-1)//2)*poch(a,q,n+j)/poch(q,q,n-j)*B[j]
    return factor(cancel((1-a*q**(2*n))/(1-a)*s)) if a!=1 else None
B=[beta(n) for n in range(8)]
def alpha1(n):
    if n==0: return B[0]
    s=0
    for j in range(n+1):
        # (a;q)_{n+j}(1-aq^{2n})/(1-a) at a=1: (q;q)_{n+j-1}(1-q^{2n}) for n>=1
        s+=(-1)**(n-j)*q**((n-j)*(n-j-1)//2)*poch(q,q,n+j-1)*(1-q**(2*n))/poch(q,q,n-j)*B[j]
    return factor(cancel(s))
for n in range(8): print(n, alpha1(n))
print('a=q')
for n in range(7): print(n, alpha(n,q,B))
