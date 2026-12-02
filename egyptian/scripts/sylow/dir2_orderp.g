out:=OutputTextFile("dir2_orderp.txt",false); SetPrintFormattingStatus(out,false);
for n in [2..400] do
  if n in [256,384] then continue; fi;
  for p in PrimeDivisors(n) do
    if n mod p^2 = 0 then continue; fi;
    for i in [1..NrSmallGroups(n)] do
      G:=SmallGroup(n,i); S:=SylowSubgroup(G,p);
      if IsNormal(G,S) then continue; fi;
      cs:=List(ConjugacyClasses(G),Size);
      Np:=Sum(Filtered(cs,s->s mod p<>0));
      AppendTo(out,n," ",i," ",p," ",Np," ",Size(Centralizer(G,S))," ",Size(Normalizer(G,S)),"\n");
    od;
  od;
od; CloseStream(out); QUIT;
