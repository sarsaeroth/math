# Claim tested: the two-sided form with parameters (s,u) is proportional to the Stieltjes convergent v_{s+u} (or a neighbour).
exec(open('twopoint.py').read().split('W=None')[0])
from math import lcm, gcd
A=[0,1]; B=[1,2]
for n in range(2,40):
    A.append(2*n*A[-1]-(n-1)**2*A[-2]); B.append(2*n*B[-1]-(n-1)**2*B[-2])
for (s,u) in [(1,1),(2,3),(3,3),(1,7),(5,5),(2,10)]:
    P,_=build(s,u); q,p=form(P,s)
    hits=[n for n in range(1,39) if q*A[n]==p*B[n]]
    print(f"s={s} u={u} s+u={s+u}: proportional to Stieltjes v_n for n in {hits}")
