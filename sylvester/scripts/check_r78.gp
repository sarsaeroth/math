\\ check_r78.gp -- checks for round 78 (writeup round78/writeup/round78.tex and note sec:r78).
\\ Each block prints "Block k: N failures".  Verdicts are exact (integers, rationals) unless marked.
\\ Run:  gp -q -f check_r78.gp > check_r78.out   (PARI/GP 2.17, under a 1 GB memory cap)
default(parisize, 200*10^6);
default(realprecision, 38);
eps(k) = 2^((k%8==0) + (k%12==0));
rho(k) = eps(k)/(k^2*eulerphi(k));
J(g,I) = {my(r=1); for(j=1,I, if(g%j==0, r=j)); r};
dl(l) = lcm(znorder(Mod(2,l)), znorder(Mod(3,l)));
coprimepart(N,m) = {my(g); N=abs(N); m=6*m; while((g=gcd(N,m))>1, N/=g); N};
G(n) = gcd(2^n-1, 3^n-1);

\\ ---------------------------------------------------------------- Block 1: c_I (Prop. 2)
\\ Formula (i): c_I = sum_{g|L} delta_g J(g) - 1, delta_g = sum_{d|L/g} mu(d) rho(g d)   (inclusion-exclusion)
\\ Formula (ii): c_I = sum_{m|L} rho(m) (J*mu)(m) - 1                                     (Moebius inversion)
cI1(I) = {my(L=lcm(vector(I,j,j)), S=0, E=0); fordiv(L,g, my(dg=sumdiv(L/g,d,moebius(d)*rho(g*d))); S+=dg; E+=dg*J(g,I)); [S,E-1]};
cI2(I) = {my(L=lcm(vector(I,j,j))); sumdiv(L,m, rho(m)*sumdiv(m,g,J(g,I)*moebius(m/g))) - 1};
{
  my(f=0, expect=[1/4,25/72,13/32,283/640,3457/7200,1056101/2116800,1491031/2822400],
     prev=0, r1, r2);
  for(I=2,16,
    r1=cI1(I); r2=cI2(I);
    if(r1[1]!=1, f++; print("  sum delta_g != 1 at I=",I));
    if(r1[2]!=r2, f++; print("  formulas disagree at I=",I));
    if(I<=8 && r1[2]!=expect[I-1], f++; print("  c_I mismatch at I=",I));
    if(r1[2]<=prev, f++; print("  c_I not increasing at I=",I)); prev=r1[2];
    if(I<=8 || I==12 || I==16, print("  c_",I," = ",r1[2]," = ",precision(r1[2]*1.,8))));
  if(1+1/64+1/144+1/576 != 295/288, f++);
  \\ eps(k)-1 = [8|k]+[12|k]+[24|k]
  for(k=1,10^4, if(eps(k)-1 != (k%8==0)+(k%12==0)+(k%24==0), f++));
  my(cinf=295/288*zeta(2)-1); print("  c_infinity = (295/288)zeta(2)-1 = ",precision(cinf,10));
  if(abs(cinf-0.684915103195)>1e-11, f++);
  if(cI1(16)[2]>=cinf, f++);
  \\ c_2 = 1/4 elementary: l = +-1 mod 24 <=> (2/l)=(3/l)=1, for l<10^5
  forprime(l=5,10^5, if(((l%24==1)||(l%24==23)) != (kronecker(2,l)==1 && kronecker(3,l)==1), f++));
  print("Block 1: ",f," failures");
}

\\ ---------------------------------------------------------------- Block 2: Chebotarev sums at y=10^5 (floating point sums of logs)
{
  my(f=0, y=10^5, s2=0., sfull=0., SI=vector(16), s20=0., d, i, Ls=vector(16,I,lcm(vector(I,j,j))));
  forprime(l=y+2, 20*y+1,
    d=dl(l); i=(l-1)/d;
    if(d<=y, s20+=log(l); if(l<=2*y+1, sfull+=log(l)));
    if(l<=2*y+1 && (l%24==1 || l%24==23), s2+=log(l); if(d>y, f++));
    if(l<=16*y+1, for(I=2,16, if(l<=I*y+1 && J(gcd(i,Ls[I]),I)*y>=l-1, SI[I]+=log(l)))));
  print("  I=2 sum (l = +-1 mod 24 in (y+1,2y+1]) / y = ",precision(s2/y,8));
  if(abs(s2/y-0.2470)>5e-5, f++);
  if(abs(SI[2]-s2)>1e-20, f++);
  my(claim=[0.3439,0.3992,0.4353,0.4731,0.4901,0.5240,0.5330,0.5445,0.5527,0.5695,0.5752,0.5817,0.5860,0.5919]);
  for(I=3,16, my(v=SI[I]/y); if(abs(v-claim[I-2])>6e-5, f++; print("  S_I mismatch I=",I," ",v));
     if(I==3||I==4||I==6||I==12||I==16, print("  S_",I,"(y)/y = ",precision(v,6),"   c_I = ",precision(cI2(I)*1.,6))));
  print("  full mass of l in (y+1,2y+1] with d_l<=y, /y = ",precision(sfull/y,6));
  if(abs(sfull/y-0.3011)>6e-5, f++);
  print("  mass of l in (y+1,20y+1] with d_l<=y, /y = ",precision(s20/y,6));
  if(abs(s20/y-0.6214)>6e-5, f++);
  for(I=2,16, if(SI[I]>s20+1e-20, f++));
  print("Block 2: ",f," failures");
}

\\ ---------------------------------------------------------------- Block 3: cyclotomic identities (Lemma 4, Prop. 5)
Aint(m) = {my(F=factor(coprimepart(G(m),m)), P=1, l); for(i=1,#F~, l=F[i,1]; if(dl(l)==m, P*=l^min(valuation(2^m-1,l),valuation(3^m-1,l)))); P};
Blcm(m) = {my(P=1); fordiv(m,j, fordiv(m,k, if(lcm(j,k)==m, P*=coprimepart(gcd(polcyclo(j,2),polcyclo(k,3)),m)))); P};
Cmob(m) = {my(Q=1); fordiv(m,n, Q*=G(n)^moebius(m/n)); coprimepart(Q,m)};
Eone(m) = {my(P=1, F=polcyclo(m,2)); for(g=0,m-1, P*=coprimepart(gcd(F,2^g-3),m)); P};
Eone_rhs(m) = {my(F=factor(coprimepart(G(m),m)), R=1, l); for(i=1,#F~, l=F[i,1]; if(dl(l)==m && znorder(Mod(2,l))==m, R*=l^F[i,2])); R};
{
  my(f=0, nz=0, A, B, C);
  for(m=3,60,
    A=Aint(m); B=Blcm(m); C=Cmob(m);
    if(B!=C || C!=A, f++; print("  (b),(c),A disagree at m=",m));
    if(type(C)!="t_INT", f++);
    if(A>1, nz++; if(log(A)<log(m+1), f++));
    if(Eone(m)!=Eone_rhs(m), f++; print("  one-base piece fails at m=",m));
    if(isprime(m) && A!=G(m), f++));
  print("  (b)=(c)=exp A(m) for 3<=m<=60; A(m)>0 for ",nz," of these m");
  \\ ideal norms (d), exact integers, 3<=m<=24
  for(m=3,24,
    my(K=nfinit(polcyclo(m)), P=1);
    for(a=0,m-1, for(b=0,m-1, if(gcd([a,b,m])==1,
      P*=coprimepart(idealnorm(K,idealadd(K,2-x^a,3-x^b)),m))));
    if(P!=Aint(m)^eulerphi(m), f++; print("  ideal norm identity fails at m=",m)));
  print("Block 3: ",f," failures");
}

\\ ---------------------------------------------------------------- Block 4: the family E_n (conductor, discriminant, 2-adic model)
En(n) = ellinit([0,1+2^n,0,2^n,0]);
{
  my(f=0, E, Em, gr, M, R, E2);
  for(n=5,16,
    M=2^n-1; R=factorback(factor(M)[,1]);
    E=En(n); gr=ellglobalred(E);
    if(gr[1]!=2*R, f++; print("  conductor fails n=",n));
    Em=ellchangecurve(E,gr[2]);
    if(abs(Em.disc)!=2^(2*n-8)*M^2, f++; print("  Delta_min fails n=",n));
    if(E.j != 256*(4^n-2^n+1)^3/(4^n*M^2), f++);
    \\ explicit 2-adic model Y^2+XY = X^3+2^(n-2)X^2+2^(n-4)X (x=4X, y=8Y+4X)
    E2=ellinit([1,2^(n-2),0,2^(n-4),0]);
    if(E2.disc != 2^(2*n-8)*M^2 || E2.c4 != 4^n-2^n+1 || E2.j != E.j, f++; print("  2-adic model fails n=",n));
    if(ellchangecurve(E,[2,0,1,0])[1..5] != E2[1..5], f++; print("  change of variables fails n=",n));
    \\ multiplicative reduction at every p | N: c4 is a unit at p on the model E2
    my(F=factor(2*R)[,1]); for(i=1,#F, if(E2.c4 % F[i]==0, f++)));
  print("  N_n = 2 rad M_n and Delta_min = 2^(2n-8) M_n^2 checked for 5<=n<=16");
  print("Block 4: ",f," failures");
}

\\ ---------------------------------------------------------------- Block 5: the orbit congruence E_n <-> E_{2n}, torsion, Landen step
{
  my(f=0, A, B, g, T, L, Liso, gl=[]);
  for(n=3,12,
    A=En(n); B=En(2*n); g=0;
    forprime(p=3,3000, if((4^n-1)%p, g=gcd(g, ellap(A,p)-ellap(B,p))));
    gl=concat(gl,g);
    if(g != if(n%2,4,8), f++; print("  orbit gcd wrong at n=",n));
    T=elltors(A)[2]; if(n%2, if(T!=[2,2], f++), if(T!=[4,2] && T!=[8,2], f++));
    if(elltors(B)[2]!=[4,2] && elltors(B)[2]!=[8,2], f++);
    \\ quotient of E_{2n} by <(0,0)> has the j-invariant of Y^2 = X(X-(2^n+1)^2)(X-(2^n-1)^2)
    L=ellinit([0,-((2^n+1)^2+(2^n-1)^2),0,(2^n+1)^2*(2^n-1)^2,0]);
    Liso=ellinit(ellisogeny(B,[0,0])[1]);
    if(Liso.j != L.j, f++; print("  Landen step fails at n=",n)));
  print("  gcd_{p<=3000, p not | 2M_{2n}} (a_p(E_n)-a_p(E_{2n})), n=3..12: ",gl);
  print("Block 5: ",f," failures");
}

\\ ---------------------------------------------------------------- Block 6: modular degrees (v_2, offset; normalisation for n<=8)
{
  my(f=0, E, N, d, v2, expect=[2,3,4,8,7,10,7,14,8,14], off=[]);
  for(n=5,14,
    E=ellminimalmodel(En(n)); N=ellglobalred(E)[1]; d=ellmoddegree(E);
    v2=valuation(d,2); if(v2!=expect[n-4], f++; print("  v2(delta) mismatch n=",n));
    off=concat(off, precision(log(d)/log(2)-n-log(N)/log(2),5)));
  print("  v_2(delta_n), n=5..14: ",expect);
  print("  log2(delta_n) - n - log2(N_n), n=5..14: ",off);
  for(n=5,8,
    E=ellminimalmodel(En(n)); N=ellglobalred(E)[1]; d=ellmoddegree(E);
    my(L2=lfun(lfunsympow(E,2),2), R=d*2*Pi*E.area/(N*L2));
    if(abs(R-1)>1e-20, f++; print("  normalisation fails n=",n)));
  print("Block 6: ",f," failures");
}

\\ ---------------------------------------------------------------- Block 7: constants (Prop. 7)
{
  my(f=0, T=10^6, s=0., P, Pi0, k7);
  for(t=1,T, s+=eps(t)/(t*eulerphi(t)));
  \\ local factors: sum_t f(t) = prod_p F_p, F_p = 1+p/((p-1)(p^2-1)); 8|t, 12|t, 24|t corrections give 397/380
  if(1+1/40+3/190+3/760 != 397/380, f++);
  if(1+2/(1*3) != 5/3 || 1+3/(2*8) != 19/16, f++);
  P=prodeuler(p=2,10^7, 1+p/((p-1)*(p^2-1)));   \\ tail factor < exp(2/10^7)
  Pi0=397/380*P; k7=Pi0-1;
  print("  sum_t eps(t)/(t phi(t)) = (397/380) prod_p(1+p/((p-1)(p^2-1))) = ",precision(Pi0,8),"   partial sum to 10^6: ",precision(s,8));
  if(abs(s-Pi0)>3e-5, f++);
  print("  constant of Prop. 7: ",precision(k7,6),"  (report's 4*sum = ",precision(4*Pi0,6),")");
  if(abs(k7-1.30245)>1e-4, f++);
  print("Block 7: ",f," failures");
}
quit
