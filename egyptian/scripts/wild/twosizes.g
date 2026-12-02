out:=OutputTextFile("twosizes.txt",false); SetPrintFormattingStatus(out,false);
for n in [2^4,2^5,2^6,2^7,3^4,3^5,3^6,5^4] do
  for i in [1..NrSmallGroups(n)] do
    G:=SmallGroup(n,i);
    if IsAbelian(G) then continue; fi;
    s:=Set(List(ConjugacyClasses(G),Size));
    if Length(s)=2 then
      AppendTo(out,n," ",i," rank ",RankPGroup(G)," class ",NilpotencyClassOfGroup(G)," sizes ",s,
        " |G:Z| ",n/Size(Centre(G))," expG/Z ",Exponent(G/Centre(G))," |G'| ",Size(DerivedSubgroup(G)),"\n");
    fi;
  od;
od; CloseStream(out); QUIT;
