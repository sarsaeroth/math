\\ Round 69, refined density: Theorem C' (general k).  For k coprime to d, e k = 1 mod d:
\\ (M_e/Phi_d(2)) = prod_{t | rad d} eps(T t, k), eps(j,k) = (M_{k^-1 mod j} / M_j)  [ = -1 iff k<j<2k when j>k ].
\\ For T <= T0 and k < K: only j = T t < 2K matter (others are > 2k and give +1); such t involve only primes < 2K.
\\ c2(T) = P( exists odd k in [2,K), gcd(k, T*S)=1, value -1 ), S random subset of odd primes < 2K not dividing T,
\\ each included with probability 1/p.  Exact rationals.  Output feeds the bound A/3 + sum W(T) c(T).
radodd(T)=my(f=factor(T>>valuation(T,2))[,1]); factorback(f);
W(T)=1/(2*T*radodd(T));
eps(j,k)=if(j==1,1, if(j>k, if(j<2*k,-1,1), kronecker(2^lift(Mod(k,j)^-1)-1, 2^j-1)));
K=30; T0=30;
SQF=select(t->issquarefree(t), vector(2*K,i,i));
c2(T)={my(V=select(p->p%2 && T%p, primes([3,2*K-1])), base=concat([2],factor(radodd(T))[,1]~), ok=0);
  forsubset(#V,s, my(S=vecextract(V,s), SS=Set(S), R=Set(concat(base,S)), pr=1, cert=0, PRS=prod(i=1,#S,S[i]));
    for(i=1,#V, pr*=if(setsearch(SS,V[i]),1/V[i],1-1/V[i]));
    \\ squarefree t | rad(d) with T t < 2K: t squarefree, all prime factors in R
    my(J=List()); for(i=1,#SQF, my(t=SQF[i]); if(T*t>=2*K, break); if(t==1 || #setminus(Set(factor(t)[,1]~),R)==0, listput(J,T*t)));
    forstep(k=3,K-1,2, if(gcd(k,T*PRS)>1, next);
      my(v=1); for(i=1,#J, v*=eps(J[i],k)); if(v==-1, cert=1; break));
    if(cert, ok+=pr));
  ok};
{
RES=vector(T0,T, if(T<=2,1,c2(T))); my(res=RES);
print("c2(T), T<=",T0,": ",res);
my(s=0); for(T=1,T0, s+=W(T)*res[T]);
print("sum_{T<=",T0,"} W(T) c2(T) = ",s*1.," (exact rational computed)");
}

\\ ---- combined bound: T<=30 general-k c2(T); 30<T<=60 exact c(T) with k in (T/2,T); 60<T<=2e5: 1-2/T ----
cands(T)=select(k->k%2 && gcd(k,T)==1, vector(max(0,T-1-floor(T/2)),i,floor(T/2)+i));
\\ exact c(T) by enumerating subsets of relevant primes (if few)
cexact(T)={my(K=cands(T)); if(#K==0, return(0));
  my(V=[]); for(i=1,#K, V=setunion(V,Set(factor(K[i])[,1]~)));
  if(#V>20, return(-1));
  my(pf=0); \\ probability of failure
  forsubset(#V,s, my(S=vecextract(V,s), pr=prod(i=1,#V, if(setsearch(Set(S),V[i]),1/V[i],1-1/V[i])));
     my(fail=1); for(i=1,#K, my(hit=0); for(t=1,#S, if(K[i]%S[t]==0, hit=1; break)); if(!hit, fail=0; break));
     if(fail, pf+=pr));
  1-pf};
\\ for T>60: by Bertrand there is a prime q in (T/2,T); it is odd, coprime to T and an admissible candidate;
\\ failure needs q in S, probability 1/q < 2/T.  So c(T) >= 1-2/T.
cbound(T)={if(#primes([floor(T/2)+1,T-1])==0, error("no prime")); 1-2/T};
{
my(res=RES, S=0, s3=0, s4=0);
for(T=1,30, S+=floor(W(T)*res[T]*10^20)/10^20);
for(T=31,60, my(ce=cexact(T)); if(ce<0, ce=cbound(T)); s3+=floor(W(T)*ce*10^20)/10^20);
for(T=61,200000, s4+=floor(W(T)*(1-2/T)*10^20)/10^20);
my(A=zeta(2)*zeta(3)/zeta(6), Ev=S+s3+s4);
print("even: T<=30 ",S*1.,"  30<T<=60 ",s3*1.,"  60<T<=2e5 ",s4*1.,"  total (rigorous lower bound) ",Ev*1.);
print("FINAL C1 >= A/3 + even = ",A/3+Ev,"   ceiling A = ",A);
}
