import sympy as sp
q=sp.symbols('q'); I=sp.I
def poch(y,base,n): return sp.prod([1-y*base**i for i in range(n)]) if n>0 else sp.Integer(1)
def qb2(n,k):
    if k<0 or k>n: return sp.Integer(0)
    return sp.cancel(poch(q**2,q**2,n)/(poch(q**2,q**2,k)*poch(q**2,q**2,n-k)))
prev=None
for n in range(0,6):
    C=sp.expand(sp.cancel(sum(I**(r%4)*q**sp.Rational(r*(r-1),2)*q**(-r)*qb2(2*n,n+r) for r in range(-n,n+1))))
    Cf=sp.factor(C,extension=I)
    print(n, Cf)
    if prev is not None: print('   ratio', sp.factor(sp.cancel(C/prev),extension=I))
    prev=C
