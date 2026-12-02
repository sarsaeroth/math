out:=OutputTextFile("dir2_maxcent.txt",false); SetPrintFormattingStatus(out,false);
for q in [[2,7],[3,5],[5,3],[7,3]] do
  for k in [1..q[2]] do
    for i in [1..NrSmallGroups(q[1]^k)] do
      P:=SmallGroup(q[1]^k,i);
      AppendTo(out,q[1]," ",k," ",i," ",Size(Centre(P))," ",
        List(MaximalSubgroups(P),M->Size(Centralizer(P,M))),"\n");
    od;
  od;
od; CloseStream(out); QUIT;
