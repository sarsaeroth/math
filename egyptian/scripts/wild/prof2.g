out:=OutputTextFile("profiles_rank.txt",false); SetPrintFormattingStatus(out,false);
for pr in [[2,5],[2,6],[2,7],[3,5],[3,6]] do
  p:=pr[1]; N:=pr[2]; n:=p^N;
  for i in [1..NrSmallGroups(n)] do
    G:=SmallGroup(n,i);
    ce:=SortedList(List(ConjugacyClasses(G),x->Size(Centralizer(G,Representative(x)))));
    AppendTo(out,p," ",N," ",RankPGroup(G)," ",ce,"\n");
  od;
od; CloseStream(out); QUIT;
