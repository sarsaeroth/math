import sympy as sp, ast, re, itertools
from ratios import ratio, p, u
U,b,c,a,s=sp.symbols('U b c a s')
def templates(x):
    Ba=(1-b*U)*(1-x*U/b)*c*U/((1-c*U)*(1-x**2*U**2))
    Ga=(1-a*U)*(1-b*U)*x*U/((1-x*U)*(1-a*b*x*U**2))
    return {'Ba':(Ba,[b,c]),'Ga':(Ga,[a,b])}
def tryall(X,bv):
    R=ratio(X,bv); out=[]
    for eps in (0,1):
        if X=='C': x=p**2; Rx=R.subs(u,U*p**eps)
        else: x=p**4; Rx=sp.factor(R.subs(u,sp.sqrt(U)*p**eps))
        for sh in range(0,3):   # index shift n -> n+sh in template
            for name,(T,vars_) in templates(x).items():
                Ts=T.subs(U,U*x**sh)
                num=sp.numer(sp.together(Rx-Ts))
                eqs=sp.Poly(sp.expand(num),U).coeffs()
                try: sol=sp.solve(eqs,vars_,dict=True)
                except Exception as e: sol=[]
                for so in sol:
                    if all(v in so for v in vars_): out.append((eps,sh,name,so))
    return R,out
if __name__=='__main__':
    for line in open('bvec2.log'):
        m=re.match(r"(\w) b= (\(.*?\))",line); X=m.group(1); bv=ast.literal_eval(m.group(2))
        R,o=tryall(X,bv)
        print(X,bv,'ratio',R)
        for e in o: print('   eps',e[0],'shift',e[1],e[2],e[3])
        print(flush=True)
