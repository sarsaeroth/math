\\ Brute force: for each F_p-isomorphism class of E: y^2 = x^3+ax+b (p>=5), print
\\   p a b t |Aut_Fp(E)| c_m for each prime power m in MS,
\\ where c_m = number of Frobenius-stable (i.e. F_p-rational) cyclic subgroups of order m.
\\ Method: C = <P> is stable iff x(P)^p = x([c]P) for some unit c mod m; test on one root of each
\\ irreducible factor of the primitive m-division polynomial (ellxn = x-coordinate of [c]P).
default(parisizemax,10^9);
MS=[2,3,4,5,7,8,9,11,13,16,17,19,23,25];
cnt(E,m,p) = {
  my(l=factor(m)[1,1], f, g, fa, tot=0, al, alp, XN, ok);
  if(m==2, return(#polrootsmod(x^3+E.a4*x+E.a6, p)));
  f = elldivpol(E,m); g = elldivpol(E,m/l); f = f/gcd(f,g);
  XN = vector(m\2, c, if(gcd(c,m)==1, ellxn(E,c), 0));
  fa = factormod(lift(f), p)[,1];
  for(i=1,#fa,
    al = Mod(Mod(1,p)*x, fa[i]); alp = al^p; ok=0;
    for(c=1,m\2, if(gcd(c,m)==1,
        if(subst(lift(XN[c][1]),x,al) == alp*subst(lift(XN[c][2]),x,al), ok=1; break)));
    if(ok, tot += poldegree(fa[i])));
  tot / (eulerphi(m)/2);
}
{
forprime(p=5,61,
  for(a=0,p-1, for(b=0,p-1,
    if((4*a^3+27*b^2)%p==0, next);
    canon=1; st=0;
    for(u=1,p-1, my(a2=a*u^4%p, b2=b*u^6%p);
       if(a2==a && b2==b, st++);
       if(lex([a2,b2],[a,b])<0, canon=0; break));
    if(!canon, next);
    E=ellinit([a,b],p); t=ellap(E);
    v=vector(#MS, i, if(p%MS[i]==0 || (MS[i]%p==0), -1, cnt(E,MS[i],p)));
    print(p," ",a," ",b," ",t," ",st," ",strjoin(apply(z->Str(z),v)," ")))))
}
