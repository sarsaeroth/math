import sympy as sp
q,N,M=sp.symbols('q N M')
def poch(y,n): return sp.prod([1-y*q**i for i in range(n)]) if n>0 else sp.Integer(1)
def qb(n,k):
    if k<0 or k>n: return 0
    return sp.cancel(poch(q,n)/(poch(q,k)*poch(q,n-k)))
# 1) direct check of finite identity for n<=12
ok=all(sp.expand(sp.cancel(sum((-1)**m*q**(m*m-m)*qb(2*n,n+2*m) for m in range(-n,n+1)) - q**(n*(n-1)//2)*sp.prod([1+q**i for i in range(1,n+1)])))==0 for n in range(0,13))
print('finite identity n<=12:',ok)
# 2) q-Zeilberger certificate: F(n+1,m) - c(n) F(n,m) = G(n,m+1)-G(n,m), G=R F, c = q^n(1+q^{n+1})
r_n = (1-q*N**2)*(1-q**2*N**2)/((1-q*N*M**2)*(1-q*N/M**2))      # F(n+1,m)/F(n,m)
r_m = -M**2*(1-N/M**2)*(1-N/(q*M**2))/((1-q*N*M**2)*(1-q**2*N*M**2))  # F(n,m+1)/F(n,m)
c = N*(1+q*N)
# ansatz R = P(N,M)/((1-q N/M^2)) * something; try P polynomial in N, M, 1/M with unknowns
cs=[]; P=0
for i in range(0,3):
    for j in range(-4,5):
        a=sp.Symbol(f'a_{i}_{j}'); cs.append(a); P+=a*N**i*M**j
for den in [(1-q*N/M**2), (1-q*N*M**2)*(1-q*N/M**2), sp.Integer(1), (1-q*N*M**2)]:
    R=P/den
    expr=sp.together(r_n - c - (R.subs(M,M*q)*r_m - R))
    num=sp.expand(sp.numer(expr))
    eqs=sp.Poly(num,N,M).coeffs()
    sol=sp.solve(eqs,cs,dict=True)
    if sol and any(v!=0 for v in sol[0].values()):
        Rs=sp.factor(R.subs(sol[0]).subs({a:0 for a in cs}))
        print('certificate R =',Rs,' (denominator ansatz',den,')'); break
else: print('no certificate found in ansatz')
