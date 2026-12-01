# Claims tested for Stieltjes convergents A_n/B_n of delta:
#  (i)  log B_n - log n! - 2 sqrt(n) stays bounded  => height*error ~ (n!)^2
#  (ii) gcd(B_n, n!) small (q_n essentially a p-adic unit at p<=n): condition (c)
from math import gcd, factorial as fact, log, sqrt
A=[0,1]; B=[1,2]
for n in range(2,61):
    A.append(2*n*A[-1]-(n-1)**2*A[-2]); B.append(2*n*B[-1]-(n-1)**2*B[-2])
for n in (10,20,30,40,50,60):
    g=gcd(B[n],fact(n)); ga=gcd(A[n],B[n])
    print(f"n={n} logB-logn!-2sqrt n={log(B[n])-log(fact(n))-2*sqrt(n):.3f}  log gcd(B,n!)={log(g):.2f} (log n!={log(fact(n)):.1f})  gcd(A,B)={ga}")
