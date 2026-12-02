import sympy as sp
q=sp.symbols('q')
def poch(x,base,n): return sp.prod([1-x*base**i for i in range(n)]) if n>0 else sp.Integer(1)
FU=lambda j,l: q**(2*j*j+2*j+l*l)*poch(q,q**2,j+l+1)/(poch(q,q,2*l)*poch(q,q,2*j+1))
FV=lambda j,l: q**(2*j*j+l*l+l)*poch(q,q**2,j+l+1)/(poch(q,q,2*l+1)*poch(q,q,2*j))
def cyclo_only(expr):
    num,den=sp.fraction(sp.factor(sp.cancel(expr)))
    for f,_ in sp.factor_list(num)[1]:
        if f.is_polynomial(q) and sp.degree(f,q)>0:
            # cyclotomic check
            if not any(sp.expand(f - sp.cyclotomic_poly(n,q))==0 or sp.expand(f+sp.cyclotomic_poly(n,q))==0 for n in range(1,80)):
                return False
    return True
for name,F in (('U',FU),('V',FV)):
    for (al,be) in [(1,1),(1,2),(2,1),(1,3),(3,1),(2,3),(3,2)]:
        ok=True
        for s in range(1,7):
            terms=[F(j,l) for j in range(0,s+1) for l in range(0,s+1) if al*j+be*l==s]
            if not terms: continue
            if not cyclo_only(sum(terms)): ok=False; break
        print(name,(al,be),'closed along line' if ok else 'not closed')
