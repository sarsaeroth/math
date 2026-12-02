# char_profiles.g -- class equations (sorted centralizer orders) and generator rank for all groups of order p^N.
# Output lines "p N rank id [centralizer orders]" to char_profiles.txt (appends).
out:=OutputTextFile("char_profiles.txt",true); SetPrintFormattingStatus(out,false);
for pr in PRS do
  p:=pr[1]; N:=pr[2]; n:=p^N;
  for i in [1..NrSmallGroups(n)] do
    G:=SmallGroup(n,i);
    ce:=SortedList(List(ConjugacyClasses(G),x->Size(Centralizer(G,Representative(x)))));
    AppendTo(out,p," ",N," ",RankPGroup(G)," ",i," ",ce,"\n");
  od;
od; CloseStream(out); QUIT;
