from sympy import symbols, cancel, factor
p=symbols('p'); x=p**2
def poch(a,b,n):
    r=1
    for i in range(n): r*=(1-a*b**i)
    return r
def al(r): return 1 if r==0 else (-1)**r*p**(r*(r-1)//2)*(1+p**r)
for n in range(7):
    b=factor(cancel(sum(al(r)/(poch(x,x,n-r)*poch(x,x,n+r)) for r in range(n+1))))
    print(n,b)
