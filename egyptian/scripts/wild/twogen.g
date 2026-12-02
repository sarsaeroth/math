# For p-groups of order p^N: class-equation profiles (sorted centralizer orders) of all groups vs 2-generated ones.
out:=OutputTextFile("twogen.txt",false); SetPrintFormattingStatus(out,false);
for pr in [[3,3],[3,4],[3,5],[3,6],[5,3],[5,4],[7,3],[7,4]] do
  p:=pr[1]; N:=pr[2];
  if not SmallGroupsAvailable(p^N) then AppendTo(out,p,"^",N," unavailable\n"); continue; fi;
  all:=[]; two:=[]; both:=[];
  for i in [1..NrSmallGroups(p^N)] do
    G:=SmallGroup(p^N,i);
    ce:=SortedList(List(ConjugacyClasses(G),x->Size(Centralizer(G,Representative(x)))));
    AddSet(all,ce);
    if RankPGroup(G)<=2 then AddSet(two,ce); else AddSet(both,ce); fi;
  od;
  AppendTo(out,p,"^",N,": groups ",NrSmallGroups(p^N)," profiles ",Length(all),
     " 2-gen profiles ",Length(two)," only-from->=3-gen ",Length(Difference(all,two)),
     " shared ",Length(Intersection(two,both)),"\n");
  AppendTo(out,"  2-gen k values: ",Set(two,Length),"\n");
  AppendTo(out,"  non-2-gen-only k values: ",Set(Difference(all,two),Length),"\n");
od;
CloseStream(out); QUIT;
