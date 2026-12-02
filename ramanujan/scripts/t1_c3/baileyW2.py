import sympy as sp
from baileyW import x, poch, qb, tau, alpha1
def betap(n): return tau(n+1)/poch(x,x,n)
def alphax(n):  # a=x inversion: alpha_n = (1-a x^{2n})/(1-a) sum_j (a)_{n+j} (-1)^{n-j} x^{C(n-j,2)} beta_j/(x)_{n-j}
    a=x
    s=sum(poch(a,x,n+j)*(-1)**(n-j)*x**((n-j)*(n-j-1)//2)*betap(j)/poch(x,x,n-j) for j in range(n+1))
    return sp.factor(sp.cancel((1-a*x**(2*n))/(1-a)*s))
print('a=1 pair, n=6,7,8:',[alpha1(n) for n in (6,7,8)])
print('a=x pair:',[alphax(n) for n in range(7)])
