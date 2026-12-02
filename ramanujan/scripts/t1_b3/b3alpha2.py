import sympy as sp
exec(open('b3alpha.py').read().split('def alpha1')[0])
def alpha_a(n,beta,a):
    s=sum(poch(a,q,n+j)*(-1)**(n-j)*q**((n-j)*(n-j-1)//2)*beta(j)/poch(q,q,n-j) for j in range(n+1))
    return sp.factor(sp.cancel((1-a*q**(2*n))/(1-a)*s))
for name,F in (('U',P),('V',R)):
    beta=lambda N,F=F: q**(-N)*F(N)/poch(q,q,N)
    print(name,'a=q',[sp.count_ops(alpha_a(n,beta,q)) for n in range(6)], alpha_a(2,beta,q))
