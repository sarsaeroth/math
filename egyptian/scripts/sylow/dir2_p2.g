# |P| = p^2 data for all non-prime-power orders <= 1000 (except 768) having a prime p with p^2 || n.
# Output: n i p normal N_p N_{=p} N_{=p^2} cntF cntFZ |Z(G)|
# cntF  = #{x : |G:P| divides |x^G|}
# cntFZ = #{x : |x^G|_{p'} = |G:P| / |Z(G)|_{p'}}
out:=OutputTextFile("dir2_p2data.txt",false); SetPrintFormattingStatus(out,false);
for n in [2..1000] do
  if IsPrimePowerInt(n) or n=768 then continue; fi;
  ps:=Filtered(PrimeDivisors(n),p->PValuation(n,p)=2);
  if ps=[] then continue; fi;
  for i in [1..NrSmallGroups(n)] do
    G:=SmallGroup(n,i);
    cl:=List(ConjugacyClasses(G),Size); z:=Number(cl,c->c=1);
    for p in ps do
      m:=n/p^2; zq:=z/p^PValuation(z,p);
      AppendTo(out,n," ",i," ",p," ",IsNormal(G,SylowSubgroup(G,p))," ",
        Sum(Filtered(cl,c->c mod p<>0))," ",Sum(Filtered(cl,c->PValuation(c,p)=1))," ",Sum(Filtered(cl,c->PValuation(c,p)=2))," ",
        Sum(Filtered(cl,c->c mod m=0))," ",Sum(Filtered(cl,c->c/p^PValuation(c,p)=m/zq))," ",z,"\n");
    od;
  od;
od; CloseStream(out); QUIT;
