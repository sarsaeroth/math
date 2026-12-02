# Failure of Claim R found by dir2_p2b_claimR.g: K = SmallGroup(392,38) = (C7 x C7) : Q8, E = C3^2 <= Aut(K).
# Build G = K x| E and compute its 3-adic class-size profile.
K:=SmallGroup(392,38); A:=AutomorphismGroup(K); S:=SylowSubgroup(A,3);
Es:=Filtered(List(ConjugacyClassesSubgroups(S),Representative),x->Size(x)=9 and IsElementaryAbelian(x));
for Esub in Es do
  G:=SemidirectProduct(Esub,IdentityMapping(Esub),K);
  G:=Image(IsomorphismPcGroup(G));
  cs:=List(ConjugacyClasses(G),Size); n:=Size(G); p:=3;
  Nj:=List([0..2],j->Sum(Filtered(cs,c->PValuation(c,p)=j)));
  Print("|G|=",n,"  normal3=",IsNormal(G,SylowSubgroup(G,3))," N=",Nj," |G|/N_3=",n/Nj[1],
     " N_=3/N_3=",Nj[2]/Nj[1]," N_=9/N_3=",Nj[3]/Nj[1]," D1=",(9*Nj[1]+3*Nj[2]+Nj[3])/n,"\n");
  Print("class sizes ",Collected(cs),"\n");
  # line-by-line centralizers in K
  for y in Filtered(AsList(Esub),y->not IsOne(y)) do Print(Size(Filtered(AsList(K),k->Image(y,k)=k))," "); od; Print("\n");
od;
QUIT;
