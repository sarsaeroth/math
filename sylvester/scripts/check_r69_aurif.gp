\\ Round 69: Aurifeuillian doubling for d = 4m, m odd. Re-check of agent B's b13/b14 with exact-rational densities.
\\ Run as: gp -q aurif_fields.gp check_r69_aurif.gp
KA=[4,8,12,16];
FA=vector(#KA,i,fieldsfor(2,KA[i]));
{ for(i=1,#KA, for(j=1,#FA[i], my(g=FA[i][j][9], b=bnfinit(g,1));
     print("k=",KA[i]," g=",g," irreducible=",polisirreducible(g)," h=",b.no," r1=",b.r1," bnfcertify=",bnfcertify(b)," N=",FA[i][j][2]))); }
side(g,k)=sign(polcoef(g,k/4));
SP=[3,5,7,11,13,17,19,23,29,31];
base=prod(i=1,#SP,1-1/SP[i])*(1-1/2);   \\ prod_{p<=31}(1-1/p)
TMAX=81;
\\ status of pattern m0 (m = m0*b, b squarefree with primes >31): 2 if both halves certified
status(m)={my(sp=0,sm=0); for(i=1,#KA, my(k=KA[i]); if(gcd(k,m)>1,next);
   for(j=1,#FA[i], my(F=FA[i][j]); if(certify(F,m)==1, if(side(F[9],k)>0, sp=1, sm=1)))); sp+sm};
{
my(tot=0, dbl=0, one=0, incons=0);
forsubset(#SP,sub, my(S=vecextract(SP,sub), PS=prod(i=1,#S,S[i]));
  forstep(t=1,TMAX,2, if(t>1 && #select(p->!setsearch(Set(S),p),factor(t)[,1]~)>0, next);
    my(m0=t*PS, w=base/eulerphi(4*m0));
    my(s1=status(m0*1009), s2=status(m0*1009*1013));
    if(m0>1, my(s0=status(m0)); if(s0!=s1, incons++));
    if(s1!=s2, incons++);
    tot+=w; if(s1==2, dbl+=w, if(s1==1, one+=w))));
print("d=4m patterns enumerated: density ",1.*tot,"  (all d=4m: A/6 = ",zeta(2)*zeta(3)/zeta(6)/6,")");
print("both halves certified: >= ",floor(dbl*10^12)/10^12*1.," ; exactly one: ",1.*one);
print("square-class inconsistencies between m0, m0*q, m0*q*q': ",incons);
}
\\ adversarial: elements u*gamma^2 (u totally positive unit, gamma 2-adic unit) must never be certified
iscert_elt(F,a)={my([h,N,A,ne,r1,nf,bid,ev,g,q]=F); my(l=ideallog(nf,a,bid), v=vectorv(ne+r1,i,0));
  for(i=1,ne,v[i]=l[ev[i]]%2); my(s=nfeltsign(nf,a)); for(i=1,r1, v[ne+i]=(1-s[i])/2);
  matrank(matconcat([A,v])*Mod(1,2))>matrank(A)};
setrand(69);
{ my(n=0,bad=0); for(i=1,#KA, for(j=1,#FA[i], my(F=FA[i][j], nf=F[6], g=F[9], bnf=bnfinit(g,1), U=concat([bnf.tu[2]],bnf.fu));
    for(trial=1,300, my(gam=Mod(Pol(vector(poldegree(g),jj,random(41)-20)),g));
      if(gam==0 || idealval(nf,lift(gam),idealprimedec(nf,2)[1])>0, next);
      my(u=prod(jj=1,#U,Mod(U[jj],g)^random(4)));
      if(nf.r1>0 && vecmin(nfeltsign(nf,lift(u)))<0, u=u^2);
      n++; if(iscert_elt(F,lift(u*gam^2)), bad++))));
  print("adversarial u*gamma^2 trials ",n," false certificates ",bad); }
\\ direct sanity: for d=4m<=1200 (d notin R) where both halves are certified, factor Phi_d(2) and
\\ check each half really has an odd-exponent prime (where factorisation is feasible).
