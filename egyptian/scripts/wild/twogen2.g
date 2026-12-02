out:=OutputTextFile("twogen2.txt",false); SetPrintFormattingStatus(out,false);
for pr in [[3,5],[3,6],[2,5],[2,6],[2,7]] do
  p:=pr[1]; N:=pr[2]; n:=p^N;
  all:=[]; two:=[];
  for i in [1..NrSmallGroups(n)] do
    G:=SmallGroup(n,i);
    ce:=SortedList(List(ConjugacyClasses(G),x->Size(Centralizer(G,Representative(x)))));
    AddSet(all,ce); if RankPGroup(G)<=2 then AddSet(two,ce); fi;
  od;
  bad:=Difference(all,two);
  ineq:=c->c[1]^2 <= n*Number(c,x->x=n);
  AppendTo(out,p,"^",N,": profiles ",Length(all)," 2-gen ",Length(two)," non-2-gen-only ",Length(bad),
    "; 2-gen satisfying cmin^2<=n|Z|: ",Number(two,ineq),"/",Length(two),
    "; non-2-gen-only violating it: ",Number(bad,c->not ineq(c)),"/",Length(bad),"\n");
  for c in bad do AppendTo(out,"   only>=3gen: ",Collected(c),"  ineq ",ineq(c),"\n"); od;
od;
CloseStream(out); QUIT;
