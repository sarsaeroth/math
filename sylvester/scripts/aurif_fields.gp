\\ Copied from round69/B_obstructions/b1_fields.gp (agent B) for the Aurifeuillian check; unchanged below.
\\ B1: 2-adic + archimedean square-class certificates for Phi_d(2) in "base-root" fields.
\\ d = 2^a m, m odd >= 3. Phi_d(2) = Phi_m(c), c = 2 (a=0), -2^(2^(a-1)) (a>=1).
\\ For k with gcd(k,m)=1 and each irreducible factor g of X^k - c, x = root of g, element Phi_m(x) in K=Q[X]/g.
\\ Each primitive prime p | P_d has exactly one prime of K (over all factors g) dividing Phi_m(x), degree 1, valuation v_p.
\\ If Cl(K)[2]=0 and P_d's g-share has all exponents even, then Phi_m(x) = u*gamma^2, u totally positive unit.
\\ Certificate: class of Phi_m(x) in (prod_{pr|2} (O/pr^(2e+1))^*)/squares x signs not in image of units.
default(parisizemax, 2*10^9);
nonprim(n)={my(f=factor(n)[,1],r=f[#f]); if(n>2 && Mod(2,r)^n==1 && znorder(Mod(2,r))*r^valuation(n,r)==n, r, 1)};
cofc(a)=if(a==0,2,-2^(2^(a-1)));
\\ build field data
mkfield(g,q)={
  my(bnf=bnfinit(g,1), nf=bnf.nf, P=idealprimedec(nf,2), M=1, N=0, xv);
  for(i=1,#P, my(e=P[i].e); M=idealmul(nf,M,idealpow(nf,P[i],2*e+1));
     xv=idealval(nf,2^q*x,P[i]); \\ valuation of root x
     N=max(N, ceil((2*e+1)/xv)+1));
  my(bid=idealstar(nf,M,2), cyc=bid.cyc, ev=select(c->c%2==0,cyc,1));
  my(U=concat([bnf.tu[2]],bnf.fu), r1=nf.r1);
  my(A=matrix(#ev+r1,#U,i,j,0));
  for(j=1,#U, my(l=ideallog(nf,U[j],bid), v=vector(#ev,jj,l[ev[jj]]%2), s=apply(t->(1-t)/2,nfeltsign(nf,U[j]))); for(i=1,#ev,A[i,j]=v[i]); for(i=1,r1,A[#ev+i,j]=s[i]));
  [bnf.no, N, A*Mod(1,2), #ev, r1, nf, bid, ev, g, q];
};
phiser(m,N)={my(s=1+O(y^N)); fordiv(m,j, my(mu=if(j<N,moebius(m/j),0)); if(mu, s*=(1-y^j+O(y^N))^mu)); s};
\\ test: returns 1 if certified non-square (mod units, signs), 0 otherwise, -1 if field unusable
certify(F,m)={
  my([h,N,A,ne,r1,nf,bid,ev,g,q]=F);
  if(h%2==0, return(-1));
  my(s=truncate(phiser(m,N)), a=Mod(subst(s,y,2^q*x),g), l=ideallog(nf,a,bid));
  my(v=vectorv(ne+r1,i,0)); for(i=1,ne,v[i]=l[ev[i]]%2);
  \\ sign components zero (Phi_m positive on reals, m>=3)
  my(Av=matconcat([A,v])*Mod(1,2));
  if(matrank(Av)>matrank(A),1,0);
};

\\ fields for d=2^a m and exponent k: list of factor-fields
fieldsfor(a,k)={
  my(sg,J); if(a==0, sg=1;J=1, sg=-1;J=2^(a-1));
  my(q=J\k, Jr=J%k, f=x^k-sg*2^Jr, fa=factor(f)[,1], L=List());
  for(i=1,#fa, listput(L, mkfield(fa[i],q)));
  Vec(L);
};
