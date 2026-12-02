import sympy as sp
p=sp.symbols('p'); x=p**2
def poch(y,base,n): return sp.prod([1-y*base**i for i in range(n)]) if n>0 else sp.Integer(1)
def ppos(y,base,n): return sp.prod([1+y*base**i for i in range(n)]) if n>0 else sp.Integer(1)
ok1=ok2=ok3=True
for n in range(8):
    # pair rel a=x, base x: beta_n = sum_r alpha_r/((x;x)_{n-r}(x^2;x)_{n+r})
    b22=(-1)**n*p**(n*n)/(poch(p**4,p**4,n)*ppos(p**3,p**2,n))
    a22=lambda r: (-1)**r*p**(r*(r-1)//2)*(1-p**(2*r+1))/(1-p)
    s=sum(a22(r)/(poch(x,x,n-r)*poch(x**2,x,n+r)) for r in range(n+1))
    ok1&= sp.cancel(s-b22)==0
    b02=(-1)**n*p**(n*n-2*n)/(poch(p**4,p**4,n)*ppos(p,p**2,n))
    a02=lambda r: (-1)**r*p**sp.Rational(r*r-3*r,2)*(1-p**(4*r+2))/(1-p**2)
    s=sum(a02(r)/(poch(x,x,n-r)*poch(x**2,x,n+r)) for r in range(n+1))
    ok2&= sp.cancel(s-b02)==0
    # product identity used in 6phi5 evaluation
    ok3&= sp.cancel(poch(x**2,x,n)/(ppos(x,x,n)*ppos(p**3,p**2,n)) - poch(p**2,p,n)/ppos(p**(n+2),p,n))==0
print('W22 base pair (a=x) n<=7:',ok1,' W02 base pair n<=7:',ok2,' 6phi5 product identity:',ok3)
