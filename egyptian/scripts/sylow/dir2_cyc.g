L:=List(SplitString(StringFile("dir2_D1fp.txt"),"\n"),l->List(SplitString(l," "),Int));
c:=0; nc:=0;
for t in L do
  if Length(t)<3 then continue; fi;
  S:=SylowSubgroup(SmallGroup(t[1],t[2]),t[3]);
  if IsCyclic(S) then c:=c+1; Print("cyclic FP: ",t,"\n"); else nc:=nc+1; fi;
od;
Print("D1 false positives with cyclic Sylow: ",c,"  noncyclic: ",nc,"\n"); QUIT;
