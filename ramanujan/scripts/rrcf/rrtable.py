"""Exact minimal polynomials of R(q)^5 and R(q), q=exp(-pi*sqrt(r)), via H_D, the level-5 Hauptmodul relation and resultants."""
import cypari2, sys, json
pari=cypari2.Pari(); pari.allocatemem(15*10**8); pari.set_real_precision(600)
gp=pari
def tau_disc(r):  # r=a/b rational; tau=i sqrt(a/b)/2 root of 4b t^2 + a ; reduce by gcd
    from fractions import Fraction; from math import gcd
    r=Fraction(r); A,C=4*r.denominator,r.numerator
    g=gcd(A,C); A//=g; C//=g
    return -4*A*C
def run(r):
    D=tau_disc(r); from fractions import Fraction; rs=str(Fraction(r))
    res=gp(f"""
    my(D={D},tau=I*sqrt({rs})/2,q=exp(-Pi*sqrt({rs})),H,Fx,mx,mR5,mR,xn,Rn,R5n,fx,fR5,fR,best);
    H=polclass(D);
    xn=(eta(tau,1)/eta(5*tau,1))^6;
    Rn=q^(1/5)*prod(n=1,2000,(1-q^(5*n-1))*(1-q^(5*n-4))/((1-q^(5*n-2))*(1-q^(5*n-3))));
    R5n=Rn^5;
    Fx=polresultant(subst(H,x,j),(x^2+250*x+3125)^3-j*x^5,j);
    fx=factor(Fx)[,1]; mx=0; best=1e9;
    for(i=1,#fx, my(v=abs(subst(fx[i],x,xn))/(1+abs(xn))^poldegree(fx[i])); if(v<best,best=v;mx=fx[i]));
    fR5=factor(polresultant(mx, y^2+(11+x)*y-1, x))[,1]; mR5=0; best=1e9;
    for(i=1,#fR5, my(v=abs(subst(fR5[i],y,R5n))); if(v<best,best=v;mR5=fR5[i]));
    fR=factor(subst(mR5,y,z^5))[,1]; mR=0; best=1e9;
    for(i=1,#fR, my(v=abs(subst(fR[i],z,Rn))); if(v<best,best=v;mR=fR[i]));
    my(rts=polroots(mR), sep=vecmin(vector(#rts,i,abs(rts[i]-Rn)+if(abs(rts[i]-Rn)<1e-100,1e9,0)))); best=[best,sep];
    [D, poldegree(H), poldegree(mx), poldegree(mR5), poldegree(mR), mR5, mR, best, mx]
    """)
    return res
if __name__=='__main__':
    out=[]
    for r in sys.argv[1:]:
        v=run(r)
        D,h,dx,d5,dR=[int(v[i]) for i in range(5)]
        rec=dict(r=r,D=D,h=h,deg_x=dx,deg_R5=d5,deg_R=dR,minpoly_R5=str(v[5]),minpoly_R=str(v[6]),minpoly_x=str(v[8]),residual=str(v[7]))
        out.append(rec); print(r,D,h,dx,d5,dR, rec['minpoly_R'][:200] if dR<=12 else '', flush=True)
    json.dump(out,open('table_%s_%s.json'%(sys.argv[1].replace('/','o'),sys.argv[-1].replace('/','o')),'w'),indent=1)
