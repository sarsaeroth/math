# exact checks of the finite identities (Steps 3, 4) at rational points p (Fractions), n <= 14.  x = p^2.
# (identities between rational functions of bounded degree; 6 exact evaluation points each)
from fractions import Fraction as Fr
def poch(a,b,n):
    r=Fr(1)
    for i in range(n): r*=(1-a*b**i)
    return r
def binom(n,k,b):
    if k<0 or k>n: return Fr(0)
    return poch(b,b,n)/(poch(b,b,k)*poch(b,b,n-k))
def pw(p,e): return p**e if e>=0 else 1/p**(-e)
N=14
ok3=ok4=ok4b=okchain=True
for p in [Fr(2,3),Fr(-3,7),Fr(5,2),Fr(7,11),Fr(-9,4),Fr(1,5)]:
    x=p*p
    for n in range(N+1):
        # Step 3 (Jackson, b->0)
        l=sum(binom(n,i,x)*x**(i*(i+1)//2)/poch(-p,x,i) for i in range(n+1))/poch(-x,x,n)
        r=sum(binom(n,k,x)*(-1)**k*p**(3*k*k)/(poch(-x,x,k)*poch(-p,x,k)) for k in range(n+1))
        ok3&=(l==r)
        # Step 4 (base pair via 6phi5)
        l=sum((1 if r%2==0 else -1)*pw(p,r*(r-1)//2)*binom(2*n,n+r,x) for r in range(-n,n+1))
        ok4&=(l==(-1)**n*p**(n*n)*poch(p,x,n))
        # chain step: B_n = sum_k x^{k^2} beta'_k/(x)_{n-k}
        B=sum(binom(n,i,x)*x**(i*(i+1)//2)/poch(-p,x,i) for i in range(n+1))/poch(x**2,x**2,n)
        c=sum(x**(k*k)*(-1)**k*p**(k*k)/(poch(x*x,x*x,k)*poch(-p,x,k)*poch(x,x,n-k)) for k in range(n+1))
        okchain&=(B==c)
        # resulting pair: B_n = sum_{s in Z} (-1)^s p^{s(5s-1)/2}/((x)_{n-s}(x)_{n+s})
        r=sum((1 if s%2==0 else -1)*pw(p,s*(5*s-1)//2)/(poch(x,x,n-s)*poch(x,x,n+s)) for s in range(-n,n+1))
        ok4b&=(B==r)
print('S3 Jackson step, n<=%d:'%N,ok3)
print('S4 base pair, n<=%d:'%N,ok4)
print('chain step B_n = sum x^{k^2} beta\'_k/(x)_{n-k}, n<=%d:'%N,okchain)
print('Bailey pair (alpha_n=(-1)^n p^{n(5n-1)/2}(1+p^n), B_n) rel a=1, n<=%d:'%N,ok4b)
