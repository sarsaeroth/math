out:=OutputTextFile("dir2_criterion.txt",false); SetPrintFormattingStatus(out,false);
for n in [2..500] do
  if n in [256,384,448,480] then continue; fi;
  ps:=PrimeDivisors(n);
  for i in [1..NrSmallGroups(n)] do
    G:=SmallGroup(n,i);
    cs:=SortedList(List(ConjugacyClasses(G),Size));
    AppendTo(out,n," ",i," ",List(ps,p->[p,IsNormal(G,SylowSubgroup(G,p)),Size(Centralizer(G,SylowSubgroup(G,p)))]),
      " ",IsNilpotentGroup(G)," ",cs,"\n");
  od;
od; CloseStream(out); QUIT;
