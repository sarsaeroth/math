\\ Round 69 checks for Lemma A (Jacobi symbol of Mersenne numbers = CF parity),
\\ Lemma B (inverse residues), CF reversal, Theorem C (primitive part of Phi_d(2) non-square).
\\ Independent re-implementation (not copied from round69 scripts).
M(n)=2^n-1;
\\ normalised CF length of b/a (last partial quotient >= 2 unless b/a = 1)
cflen(b,a)=#contfrac(b/a);
nonprim(n)={my(f=factor(n)[,1],r=f[#f]); if(n>2 && Mod(2,r)^n==1 && znorder(Mod(2,r))*r^valuation(n,r)==n, r, 1)};
{ my(bad=0,n=0); for(b=2,220, for(a=1,b-1, if(gcd(a,b)>1,next); n++;
    if(kronecker(M(a),M(b)) != -(-1)^cflen(b,a), bad++; print("LemmaA fail ",a," ",b))));
  print("Lemma A: pairs ",n," failures ",bad); }
\\ PARI contfrac normalisation check: last quotient >=2 for non-integers
{ my(bad=0); for(b=2,300, for(a=1,b-1, if(gcd(a,b)>1,next); my(c=contfrac(b/a)); if(#c>1 && c[#c]<2, bad++))); print("contfrac normalisation violations: ",bad); }
\\ Lemma B with direct kronecker on Mersenne numbers
{ my(bad=0,n=0); for(j=2,260, for(k=1,j-1, if(gcd(k,j)>1,next); n++; my(e=lift(Mod(k,j)^-1));
    if(kronecker(M(e),M(j)) != if(j<2*k,-1,1), bad++; print("LemmaB fail ",k," ",j))));
  print("Lemma B: pairs ",n," failures ",bad); }
\\ CF reversal: choose expansion of j/k of even length-1 (n even); then j/e = reversed
{ my(bad=0,n=0); for(j=3,400, for(k=2,j-1, if(gcd(k,j)>1,next); n++; my(e=lift(Mod(k,j)^-1), c=contfrac(j/k));
    if((#c-1)%2==1, c=concat(c[1..#c-1],[c[#c]-1,1]));  \\ make n=#c-1 even
    my(r=Vecrev(c), v=r[#r]); forstep(i=#r-1,1,-1, v=r[i]+1/v);
    if(v!=j/e, bad++)));
  print("CF reversal: pairs ",n," failures ",bad); }
\\ Theorem C: all d<=D0, all admissible k (coprime to d, T/2<k<T)
D0=700;
{ my(bad=0,tested=0,dcov=0,dodd=0,bad2=0);
  for(d=3,D0, my(r=nonprim(d), T=d/factorback(factor(d)[,1]), P=polcyclo(d,2)/r, any=0);
    for(k=1,T-1, if(2*k>T && gcd(k,d)==1, any=1; tested++; my(e=lift(Mod(k,d)^-1));
       if(kronecker(M(e),polcyclo(d,2))!=-1, bad++; print("ThmC fail d=",d," k=",k))));
    if(r==1 && d%2, dodd++; if(issquare(P), bad2++; print("odd d square primitive part ",d));
       if(T>1 && !any, bad2++; print("odd d without k ",d)));
    if(any && r==1, dcov++));
  print("Theorem C: (d,k) pairs ",tested," failures ",bad,"; d<=",D0," with d notin R covered by some k: ",dcov,"; odd d notin R: ",dodd," problems ",bad2); }
\\ T=1 odd d: Phi_d(2)=3 mod 4 ; T=2 : 5 mod 8 (Lemma res) -- recheck
{ my(bad=0); for(d=3,1500, my(T=d/factorback(factor(d)[,1]), v=polcyclo(d,2)); if(T==1 && v%4!=3, bad++); if(T==2 && v%8!=5, bad++)); print("mod 8 residues T<=2, d<=1500: failures ",bad); }
\\ direct: primitive part P_d is not a square for 3<=d<=2000, d notin R (issquare on the integer)
{ my(bad=List()); for(d=3,2000, if(nonprim(d)>1,next); if(issquare(polcyclo(d,2)), listput(bad,d))); print("d<=2000, d notin R, P_d square: ",Vec(bad)); }
{ my(L=List()); for(d=3,2000, my(r=nonprim(d)); if(r>1 && issquare(polcyclo(d,2)/r), listput(L,d))); print("d<=2000 in R with P_d square: ",Vec(L)); }
