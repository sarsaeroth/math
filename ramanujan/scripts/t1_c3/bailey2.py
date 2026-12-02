import sympy as sp
from bailey import P,R,poch,q,Q
def alpha(beta,n,a):
    s=sum(poch(a,Q,n+j)*(-1)**(n-j)*Q**((n-j)*(n-j-1)//2)*beta(j)/poch(Q,Q,n-j) for j in range(n+1))
    if a==1:
        # (1-aQ^{2n})/(1-a) (a)_{n+j} -> limit: for n>=1 use (1-Q^{2n}) (Q)_{n+j-1}
        s=sum((poch(Q,Q,n+j-1) if n+j>=1 else 1)*(-1)**(n-j)*Q**((n-j)*(n-j-1)//2)*beta(j)/poch(Q,Q,n-j) for j in range(n+1))
        return sp.factor(sp.cancel(((1-Q**(2*n)) if n>0 else 1)*s))
    return sp.factor(sp.cancel((1-a*Q**(2*n))/(1-a)*s))
for name,F in (('U',P),('V',R)):
    for a in (sp.Integer(1),q,q**3):
        beta=lambda j,F=F,a=a: Q**j*a**(-j)*F(2*j+1)/poch(Q,Q,j)
        out=[alpha(beta,n,a) for n in range(4)]
        print(name,'a=',a,[sp.count_ops(x) for x in out]); print('   ',out[1])
