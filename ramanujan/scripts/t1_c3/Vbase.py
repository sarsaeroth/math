import sympy as sp
q=sp.symbols('q'); Q=q**2
def poch(y,base,n): return sp.prod([1-y*base**i for i in range(n)]) if n>0 else sp.Integer(1)
def astar(r):
    if r==0: return sp.Integer(1)
    return (-1)**((r*(r-1)//2)%2)*(q**sp.Rational(r*r-3*r,2)+(-1)**r*q**sp.Rational(r*r+3*r,2))
for n in range(0,7):
    b=sp.factor(sp.cancel(sum(astar(r)/(poch(Q,Q,n-r)*poch(Q,Q,n+r)) for r in range(n+1))))
    print(n,b)
