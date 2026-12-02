\\ Supersingular j-invariants for primes 5 <= p < PMAX: total n, F_p-rational s,
\\ via roots of the Deuring/Hasse polynomial H_p(l) = sum_i binom(m,i)^2 l^i (m=(p-1)/2) in F_{p^2},
\\ j = 256 (l^2-l+1)^3 / (l^2 (l-1)^2).  Cross-check s by testing every j in F_p with ellissupersingular.
\\ Output per line: p n s s_direct h(-4p) h(-p) (h(-p)=0 unless p = 3 mod 4)
default(parisizemax,1500000000); default(nbthreads,1);
PMAX=eval(getenv("PMAX"));
{forprime(p=5,PMAX,
  m=(p-1)/2;
  H=sum(i=0,m,binomial(m,i)^2*x^i)*Mod(1,p);
  T=ffinit(p,2,'t); g=ffgen(T,'t);
  R=polrootsmod(lift(H),[T,p]);
  J=Set(vector(#R,k,my(l=subst(lift(R[k]),'t,g)); 256*(l^2-l+1)^3/(l^2*(l-1)^2)));
  n=#J; s=sum(k=1,n,J[k]^p==J[k]);
  sd=sum(j=0,p-1,ellissupersingular(ellinit(ellfromj(Mod(j,p)))));
  h4=qfbclassno(-4*p); h1=if(p%4==3,qfbclassno(-p),0);
  print(p," ",n," ",s," ",sd," ",h4," ",h1));}
