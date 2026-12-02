\\ Round 71 checks (written independently of the agent scripts shapes.gp, omega_table.gp, invisibility.gp, thmW_check.py).
\\ (1) exponent shapes: multisets of exponents >=2 with sum <= 7 and gcd 1
\\ (2) Theorem C1+: Omega(M_l), 3<=l<=179; NW prime p || M_l; squarefree; and the congruence used for p^3 q^2
\\ (3) Lemma E: n<=180 with Omega(M_n)<=4 have tau(n)<=5 and Omega(M_l)<=Omega(M_n) for l | n prime; Phi_d(2)>1
\\ (4) shape invisibility with the Mersenne side conditions (subgroup H = {x = 1 mod 2l, x = +-1 mod 8}, modulus incl. 4 l^2)
\\ (5) Theorem W inequality on random pairwise coprime families and random multiplicative g (full remainder sum)
\\ (6) atoms: N_d pairwise coprime (d<=150), count of d with N_d <= 2^Y; 1093/3511 have w=2 and v_1093(M_n)>=2 when 1093 | M_n
default(parisizemax,2*10^9);
setrand(71);
parts(n,mx)={my(R=List()); if(n==0,return([[]])); for(a=2,min(n,mx), foreach(parts(n-a,a),r,listput(R,concat([a],r)))); Vec(R)};
{for(k=2,7, my(S=List()); for(n=2,k, foreach(parts(n,n),v, if(gcd(v)==1, listput(S,v))));
  print("(1) sum<=",k,": gcd-1 shapes ",Vec(S)));}
wp(p)=valuation(2^(p-1)-1,p);
{my(c4=0,c5=0,c6=0,bad=0,nsq=0,O5=List());
forprime(l=3,179, my(F=factor(2^l-1), Om=vecsum(F[,2]));
  for(i=1,#F~, if(!ispseudoprime(F[i,1]), error("psp")));
  if(!issquarefree(2^l-1), nsq++);
  if(Om<=4,c4++); if(Om==5,c5++; listput(O5,l)); if(Om==6,c6++);
  if(Om<=6, my(ok=0); for(i=1,#F~, my(p=F[i,1]); if(F[i,2]==1 && Mod(2,p^2)^(p-1)!=1, ok=1)); if(!ok,bad++)));
print("(2) primes 3<=l<=179: Omega<=4: ",c4,", Omega=5: ",Vec(O5),", Omega=6: ",c6,", non-squarefree M_l: ",nsq,", Omega<=6 without NW p||M_l: ",bad);}
\\ congruence: (1+2ls)^3 (1+2lt)^2 = 1+2l(3s+2t) mod 4l^2, and 2^l-1 = 1+2l q_l(2)
{my(bad=0); forprime(l=3,200, if((2^l-1)!=1+2*l*((2^(l-1)-1)/l), bad++);
   for(i=1,50, my(s=random(10^6),t=random(10^6)); if(((1+2*l*s)^3*(1+2*l*t)^2-1-2*l*(3*s+2*t))%(4*l^2), bad++)));
 print("(2') congruence identity failures: ",bad);}
\\ p^3 q^2 = -1 mod 8 with p,q = +-1 mod 8 forces p = 7 mod 8
{my(r=List()); foreach([1,7],p, foreach([1,7],q, if((p^3*q^2)%8==7, listput(r,[p,q])))); print("(2'') (p,q) mod 8 with p^3q^2=7: ",Vec(r));}
{my(cnt=0,bad=0); for(n=2,180, my(F=factor(2^n-1), Om=vecsum(F[,2]));
   if(Om < numdiv(n)-1, bad++);
   if(Om<=4, cnt++; if(numdiv(n)>5, bad++); fordiv(n,l, if(isprime(l), if(bigomega(2^l-1)>Om, bad++)))));
 for(d=2,3000, if(polcyclo(d,2)<=1, bad++));
 print("(3) n<=180 with Omega(M_n)<=4: ",cnt,"; failures (Omega<tau-1, tau>5, Omega(M_l)>Omega(M_n), Phi_d(2)<=1): ",bad);}
gcdext_vec(a)={my(g=a[1],c=[1]); for(i=2,#a, my(u=gcdext(g,a[i])); c=concat(c*u[1],[u[2]]); g=u[3]); if(g!=1,error("gcd")); c};
{my(bad=0,tot=0); forprime(l=11,61, my(N=2^l-1, M0=8*l^2*prod(i=2,15,prime(i))*(2^9-1)*(2^10-1));
   M0/=gcd(M0,N); while(gcd(M0,N)>1, M0/=gcd(M0,N)); if(M0%(8*l^2), next);
   foreach([[3,2],[2,5],[3,4],[2,2,3],[3,2,2,2]], a, my(c=gcdext_vec(a), P=vector(#a), X);
     for(i=1,#a, my(x=lift(Mod(N,M0)^c[i])); if(x%(2*l)!=1 || (x%8!=1 && x%8!=7), bad++);
        while(!isprime(x) || N%x==0 || setsearch(Set(P),x), x+=M0); P[i]=x);
     X=prod(i=1,#a,P[i]^a[i]); tot++;
     if((X-N)%M0, bad++);
     forprime(r=3,47, if(M0%r==0 && kronecker(r,X)!=kronecker(r,N), bad++));
     if(kronecker(2^9-1,X)!=kronecker(2^9-1,N) || kronecker(-1,X)!=kronecker(-1,N) || kronecker(2,X)!=kronecker(2,N), bad++);
     for(i=1,#a, if(P[i]%(2*l)!=1 || (P[i]%8!=1 && P[i]%8!=7), bad++))));
 print("(4) shape-invisibility instances: ",tot,", failures: ",bad);}
\\ (5) Theorem W: R(D) = sum_{d<=D squarefree} |A_d - X g(d)| >= (1-1/X) #{a: two distinct primes q1 q2 | a, q1 q2 <= D}
{my(worst=10^9); for(trial=1,300,
   my(X=5+random(30), D=200+random(3000), pr=primes(200), perm=vecsort(vector(#primes(200),i,[random(10^9),i])), A=vector(X,i,1), pos=1, g=vector(200), R=0., P2=0);
   for(i=1,X, my(k=1+random(4)); for(j=1,k, if(pos<=#pr, A[i]*=pr[perm[pos][2]]^(1+random(2)); pos++)));
   for(q=1,200, g[q]=if(trial%4==3, 1/X, if(trial%4==0, random(1.)*2/X, if(trial%4==1, (1+0.3*(random(1.)-0.5))/X, (random(1.)*6-3)/X))));
   for(d=2,D, if(!issquarefree(d) || vecmax(factor(d)[,1])>200, next);
      my(Ad=sum(i=1,X, A[i]%d==0), gd=prod(j=1,#factor(d)~, g[factor(d)[j,1]]));
      R+=abs(Ad-X*gd));
   for(i=1,X, my(f=factor(A[i])[,1]); if(#f>=2 && f[1]*f[2]<=D, P2++));
   if(P2>0, worst=min(worst, R/((1-1/X)*P2))));
 print("(5) min over trials of R(D)/((1-1/X) P2): ",worst," (Theorem W says >= 1)");}
\\ second step: omega(a) >= max(2, 2 log a/log D) implies two smallest primes have q1 q2 <= D (full factorizations of M_l)
{my(bad=0,tot=0); forprime(l=3,179, my(f=factor(2^l-1)[,1], a=2^l-1);
   foreach([10^4,10^6,10^9,10^12,10^20], D, if(#f>=max(2,2*log(a)/log(D)), tot++; if(f[1]*f[2]>D, bad++))));
 print("(5') omega => pair: instances ",tot,", failures ",bad);}
Nd(d)={if(d==2,return(3)); my(F=polcyclo(d,2), r=vecmax(factor(d)[,1])); if(r>2 && d%r==0 && (d/r^valuation(d,r))==znorder(Mod(2,r)), F/=r); F};
{my(bad=0); my(V=vector(150,d,if(d>=2,Nd(d),1)));
 for(d=2,150, for(e=d+1,150, if(gcd(V[d],V[e])>1, bad++)));
 print("(6) N_d pairwise coprime for 2<=d<=150, d!=6 handled: failures ",bad);
 foreach([50,100,200,400], Y, print("    #{d>=2: N_d<=2^",Y,"} = ",sum(d=2,6*Y+60, Nd(d)<=2^Y)," ; A*Y = ",round(1.9436*Y)));}
{print("(6') w_1093 = ",wp(1093),", w_3511 = ",wp(3511),"; min v_1093(M_{364k}), k<=30: ",vecmin(vector(30,k,valuation(2^(364*k)-1,1093))));}
