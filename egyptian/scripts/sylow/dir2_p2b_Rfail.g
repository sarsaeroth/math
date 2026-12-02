# For each Claim-R failure (K, E = C_p^2 <= Aut(K) with no E-regular K-class) listed in dir2_p2b_claimR_<p>.txt,
# build G = K x| E (p-nilpotent, t = 1) and print its p-adic profile.  A match with a normal-Sylow group needs
# |G|/N_p to be an integer dividing p-1 (Proposition N in dir2_sylow_normality.md).
# Usage: gap -q -c 'p:=3;' dir2_p2b_Rfail.g
out:=OutputTextFile(Concatenation("dir2_p2b_Rfail_",String(p),".txt"),false); SetPrintFormattingStatus(out,false);
L:=Filtered(SplitString(StringFile(Concatenation("dir2_p2b_claimR_",String(p),".txt")),"\n"),l->StartsWith(l,"NO REGULAR"));
L:=Set(List(L,l->List(SplitString(l," "){[4,5]},Int)));
for ni in L do
  K:=SmallGroup(ni[1],ni[2]); A:=AutomorphismGroup(K); S:=SylowSubgroup(A,p); cl:=ConjugacyClasses(K);
  for Esub in Filtered(List(ConjugacyClassesSubgroups(S),Representative),x->Size(x)=p^2 and IsElementaryAbelian(x)) do
    nont:=Filtered(AsList(Esub),y->not IsOne(y));
    if First(cl,c->ForAll(nont,y->not (Image(y,Representative(c)) in c)))<>fail then continue; fi;
    G:=SemidirectProduct(Esub,IdentityMapping(Esub),K);
    cs:=List(ConjugacyClasses(G),Size); n:=Size(G);
    Nj:=List([0..2],j->Sum(Filtered(cs,c->PValuation(c,p)=j)));
    AppendTo(out,ni," |G|=",n," N=",Nj," |G|/N_p=",n/Nj[1]," N_=p/N_p=",Nj[2]/Nj[1],
       " lineCentralizerOrders=",List(nont,y->Number(AsList(K),k->Image(y,k)=k)),"\n");
  od;
od;
AppendTo(out,"done\n"); QUIT;
