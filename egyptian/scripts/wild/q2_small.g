data:=[[2,[1]],[3,[1,2]],[4,[1,2,3,4,5]],[5,[1,3]],[6,[1,2,3,4,5,6,7,8,11]]];
seen:=[];
for d in data do for k in d[2] do
  G:=TransitiveGroup(d[1],k); id:=IdGroup(G);
  if not id in seen then Add(seen,id);
    P:=PCore(G,2); T:=G/P;
    if Size(P)=1 then typ:="tame"; elif IsPGroup(G) then typ:="2-group"; else typ:="wild+tame"; fi;
    ce:=Collected(SortedList(List(ConjugacyClasses(G),x->Size(Centralizer(G,Representative(x))))));
    Print(d[1],"T",k,"  ",StructureDescription(G),"  ",id,"  |O_2|=",Size(P),"  G/O_2 ",StructureDescription(T),
      "  type ", typ, "  class eq ",ce,"\n");
  fi;
od; od; QUIT;
