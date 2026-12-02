import sympy as sp, itertools
q,N,M=sp.symbols('q N M')
r_n = (1-q*N**2)*(1-q**2*N**2)/((1-q*N*M**2)*(1-q*N/M**2))
r_m = -M**2*(1-N/M**2)*(1-N/(q*M**2))/((1-q*N*M**2)*(1-q**2*N*M**2))
c = N*(1+q*N)
facs=[(1-q*N*M**2),(1-q*N/M**2),(1-N/M**2),(1-N*M**2),(1-q**2*N*M**2),(1-N/(q*M**2))]
def attempt(den,di,dj):
    cs=[]; P=0
    for i in range(0,di+1):
        for j in range(-dj,dj+1):
            a=sp.Symbol(f'a_{i}_{j+dj}'); cs.append(a); P+=a*N**i*M**j
    R=P/den
    expr=sp.together(r_n - c - (R.subs(M,M*q)*r_m - R))
    num=sp.expand(sp.numer(expr)*M**(4*dj+12))
    eqs=sp.Poly(num,N,M).coeffs()
    sol=sp.solve(eqs,cs,dict=True)
    if sol:
        Rs=R.subs(sol[0]).subs({a:0 for a in cs})
        if Rs!=0: return sp.factor(Rs)
    return None
done=False
for k in range(0,3):
    for combo in itertools.combinations(facs,k):
        den=sp.prod(combo) if combo else sp.Integer(1)
        r=attempt(den,3,6)
        if r is not None:
            print('R =',r); done=True; break
    if done: break
if not done: print('none')
