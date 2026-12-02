# Lemma C (a=x -> a=1, same beta): if (alpha',beta) is a Bailey pair rel. a=x (base x), then (alpha,beta) is one rel. a=1 with
#   alpha_0 = (1-x) alpha'_0/(1-x),  alpha_s = (1-x)[ alpha'_s/(1-x^{2s+1}) - x^{2s-1} alpha'_{s-1}/(1-x^{2s-1}) ]  (s>=1).
# Exact check with basis vectors alpha' = e_i at rational x; then the application P2' -> G3's pair.
from fractions import Fraction as Fr
def P(a,q,n):
    r=Fr(1)
    for i in range(n): r*=(1-a*q**i)
    return r
def beta(alpha,a,x,n): return sum(alpha[r]/(P(x,x,n-r)*P(a*x,x,n+r)) for r in range(n+1))
ok=True
for x in (Fr(2,5),Fr(-3,4)):
    for i in range(7):
        ap=[Fr(int(j==i)) for j in range(9)]
        al=[ap[0]]+[(1-x)*(ap[s]/(1-x**(2*s+1))-x**(2*s-1)*ap[s-1]/(1-x**(2*s-1))) for s in range(1,9)]
        ok&=all(beta(ap,x,x,n)==beta(al,1,x,n) for n in range(8))
print('Lemma C generic (basis vectors, n<=7):',ok)
q=Fr(3,7); x=q*q; T=lambda n:n*(n-1)//2
qp=lambda e: q**e if e>=0 else 1/q**(-e)
ap=[(-1)**T(r)*qp((r*r-3*r)//2)*(1-q**(4*r+2))/(1-q*q) for r in range(9)]
al=[ap[0]]+[(1-x)*(ap[s]/(1-x**(2*s+1))-x**(2*s-1)*ap[s-1]/(1-x**(2*s-1))) for s in range(1,9)]
star=[Fr(1)]+[(-1)**T(n)*(qp((n*n-3*n)//2)+(-1)**n*q**((n*n+3*n)//2)) for n in range(1,9)]
print("Lemma C applied to P2' gives G3's alpha*:",al==star)
bstar=lambda n: qp(n*n-2*n)/(P(q,x,n)*P(x*x,x*x,n))
print('and (alpha*,beta*) is a pair rel. 1:',all(beta(star,1,x,n)==bstar(n) for n in range(8)))
