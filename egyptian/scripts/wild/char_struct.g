# char_struct.g -- structural data for groups of order 3^6 with |Z| in {3,9}: rank, |Z2|, |G'|, IdGroup(G/ZZ),
ZZ:=0; Z2:=0; F:=0;
# |Phi|, IsAbelian(Phi), class-size multiset, and class sizes occurring on Z2\Z and on Phi.
out:=OutputTextFile("char_struct.txt",false); SetPrintFormattingStatus(out,false);
n:=729;
for i in [1..NrSmallGroups(n)] do
  G:=SmallGroup(n,i); ZZ:=Centre(G);
  if not Size(ZZ) in [3,9] then continue; fi;
  cc:=ConjugacyClasses(G);
  Z2:=UpperCentralSeries(G); Z2:=Z2[Length(Z2)-2];
  F:=FrattiniSubgroup(G); D:=DerivedSubgroup(G);
  sz:=Collected(List(cc,Size));
  szZ2:=Collected(List(Filtered(cc,c->Representative(c) in Z2),Size));
  szF:=Collected(List(Filtered(cc,c->Representative(c) in F),Size));
  AppendTo(out,i," rank ",RankPGroup(G)," Z ",Size(ZZ)," Z2 ",Size(Z2)," G' ",Size(D)," G/Z ",IdGroup(G/ZZ),
    " Phi ",Size(F)," abPhi ",IsAbelian(F)," cl ",NilpotencyClassOfGroup(G)," sizes ",sz," Z2sizes ",szZ2," Phisizes ",szF,"\n");
od; CloseStream(out); QUIT;
