# B_n = (1/(x^2;x^2)_n) sum_i [n,i]_x x^{i(i+1)/2}/(-p;x)_i ,  x=p^2.  Bailey alpha rel a=1 base x.
from sympy import symbols, cancel, factor, series, Rational
p=symbols('p'); x=p**2
def poch(a,b,n):
    r=1
    for i in range(n): r*=(1-a*b**i)
    return r
def binom(n,k,b): return cancel(poch(b,b,n)/(poch(b,b,k)*poch(b,b,n-k)))
def B(n): return cancel(sum(binom(n,i,x)*x**(i*(i+1)//2)/poch(-p,x,i) for i in range(n+1))/poch(x**2,x**2,n))
N=7
Bs=[B(n) for n in range(N)]
def alpha1(n):
    if n==0: return Bs[0]
    s=0
    for j in range(n+1):
        s+=(-1)**(n-j)*x**((n-j)*(n-j-1)//2)*poch(x,x,n+j-1)*(1-x**(2*n))/poch(x,x,n-j)*Bs[j]
    return factor(cancel(s))
for n in range(N): print(n, alpha1(n))
