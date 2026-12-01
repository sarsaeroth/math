# Claims tested (Stieltjes convergents A_n/B_n of delta):
#  (i)  det(B_n A_{n+1} - B_{n+1} A_n) = +-(n!)^2
#  (ii) B_n W_p - A_n is divisible by (n!)^2-ish p-adically: compare log gcd(B_n S_N - A_n, (n!)^2) with log (n!)^2
from math import gcd, factorial as fact, log
A=[0,1]; B=[1,2]
for n in range(2,62):
    A.append(2*n*A[-1]-(n-1)**2*A[-2]); B.append(2*n*B[-1]-(n-1)**2*B[-2])
N=400; S=sum((-1)**k*fact(k) for k in range(N))
for n in (10,20,30,40,50,60):
    d=B[n]*A[n+1]-B[n+1]*A[n]
    g=gcd(B[n]*S-A[n], fact(n)**2)
    print(f"n={n} det/(n!)^2={d/fact(n)**2:+.0f}  log gcd/log (n!)^2 = {log(g)/log(fact(n)**2):.4f}")
