out:=OutputTextFile("dir2_pprof.txt",false); SetPrintFormattingStatus(out,false);
for q in [[2,7],[3,5],[5,3],[7,3],[11,2],[13,2],[17,2],[19,2]] do
  for k in [1..q[2]] do
    for i in [1..NrSmallGroups(q[1]^k)] do
      G:=SmallGroup(q[1]^k,i);
      AppendTo(out,q[1]," ",k," ",Size(Centre(G))," ",SortedList(List(ConjugacyClasses(G),Size)),"\n");
    od;
  od;
od; CloseStream(out); QUIT;
