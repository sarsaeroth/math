\\ Round 70 checks (independent of the agent scripts a1_pell.gp, a3_omega4.gp):
\\ (1) Theorem C1: n>=2, bigomega(2^n-1)<=4 => some p || 2^n-1 with 2^(p-1) != 1 mod p^2; 2^n-1 never a perfect power.
\\ (2) Pell rigidity: 4^m-1 = b v^2 (b squarefree) => 2^m + v sqrt(b) is the fundamental unit of Z[sqrt b];
\\     F_j = b y^2 => 2^(2^(j-1)) + y sqrt(b) is the fundamental unit (norm -1).
\\ (3) Aurifeuillian halves of Phi_{4m}(2), m odd, d=4m not in R: which halves are squares.
default(parisizemax,2*10^9);
{my(cnt=0,bad=0,pw=0,lst=List());
for(n=2,180, my(N=2^n-1, F=factor(N), Om=vecsum(F[,2]));
  if(ispower(N), pw++);
  if(Om<=4, cnt++; if(isprime(n), listput(lst,n));
    my(ok=0); for(i=1,#F~, my(p=F[i,1]); if(F[i,2]==1 && Mod(2,p^2)^(p-1)!=1, ok=1)); if(!ok, bad++)));
print("C1: n<=180 with Omega(2^n-1)<=4: ",cnt,"; without NW prime p||2^n-1: ",bad,"; perfect powers: ",pw);
print("   primes l<=180 with Omega(M_l)<=4: ",#lst," of ",#primes([2,180]));}
\\ check that the four powerful shapes with Omega<=4 are perfect powers and p^3q^2 is not
print("shapes: ",[ispower(3^2),ispower(3^3),ispower(3^4),ispower(3^2*5^2),ispower(3^3*5^2)]);
sqfpart(N)={my(F=factor(N),s=1); for(i=1,#F~, if(F[i,2]%2, s*=F[i,1])); s};
{my(bad=0,tot=0); for(m=2,110, my(N=4^m-1, b=sqfpart(N), v=sqrtint(N/b)); if(b*v^2!=N, error("sq"));
   tot++; my(u=quadunit(4*b), X=abs(real(u)), Y=abs(imag(u)));
   \\ quadunit(4b) = fundamental unit of the order Z[sqrt b]; written x + y*w with w = sqrt(b)
   if(!(X==2^m && Y==v), bad++; print("m=",m," b=",b," fu=",u)));
 print("Pell 4^m-1, 2<=m<=110: ",tot," cases, not fundamental: ",bad);}
{for(j=1,8, my(N=2^(2^j)+1, b=sqfpart(N), y=sqrtint(N/b), u=quadunit(4*b));
   if(!(abs(real(u))==2^(2^(j-1)) && abs(imag(u))==y), print("Fermat F",j," FAIL")));
 print("Pell Fermat F_1..F_8 done");}
nonprim(n)={my(f=factor(n)[,1],r=f[#f]); n>2 && znorder(Mod(2,r))*r^valuation(n,r)==n};
{my(sq=List(),tot=0); forstep(m=3,2999,2, my(d=4*m); if(nonprim(d), next); tot++;
   my(P=polcyclo(m), a=norm(subst(P,x,1+I)), b=norm(subst(P,x,-1+I)));
   if(a*b!=polcyclo(d,2), error("prod"));
   if(issquare(a)||issquare(b), listput(sq,[m,a,b])));
 print("halves: d=4m notin R, m<3000: ",tot,"; with a square half: ",sq);}
