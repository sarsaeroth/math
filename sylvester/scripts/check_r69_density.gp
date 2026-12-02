\\ Rigorous lower bound for the phi-density of d certified by Theorem C / Lemma res.
\\ Density lemma: for each T>=1, even d with d/rad(d)=T have phi-density W(T)=1/(2*T*rad_odd(T));
\\ inside that class, the primes p not dividing 2T divide d (exactly once) "independently with probability 1/p".
\\ c(T) = P(exists odd k in (T/2,T), gcd(k,T)=1, no prime factor of k is chosen).
\\ LB = A/3 + sum_{T<=T2} W(T)*clb(T), A = zeta(2)zeta(3)/zeta(6). Exact rationals, rounded DOWN.
radodd(T)=my(f=factor(T>>valuation(T,2))[,1]); factorback(f);
W(T)=1/(2*T*radodd(T));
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
T1=60; T2=200000;
{
my(S=0, Sall=0, s1=0, s2=0, sc=0, worst=[]);
for(T=1,T2, my(w=W(T), c);
  Sall+=1.*w;
  c = if(T<=2, 1, if(T<=T1, my(ce=cexact(T)); if(ce<0, cbound(T), ce), cbound(T)));
  my(tl=floor(w*c*10^20)/10^20);
  if(T<=T1, s1+=tl, s2+=tl);
  S+=tl);
my(A=zeta(2)*zeta(3)/zeta(6));
print("A = ",A,"  A/3 = ",A/3,"  2A/3 = ",2*A/3);
print("even mass enumerated (T<=",T2,"): ",1.0*Sall,"   missing even mass: ",2*A/3-Sall);
print("even certified, T<=2: 3/4; 3<=T<=",T1,": ",1.0*(s1-3/4),"; ",T1,"<T<=",T2,": ",1.0*s2);
\\ each term was rounded down to a multiple of 1e-20, so S is a rigorous lower bound; round down again
my(Sd=floor(S*10^12)/10^12);
print("even certified total (exact rational, rounded down) >= ",Sd*1.0);
print("LOWER BOUND C >= A/3 + that = ",A/3+Sd);
print("hand-provable baseline A/3+3/4 = ",A/3+3/4,"   old 5/4");
print("c(T) small T: ",vector(24,T,if(T<=2,1,cexact(T))));
}
