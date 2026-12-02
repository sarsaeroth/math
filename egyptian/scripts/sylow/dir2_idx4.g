# For P of order 64 with |zz(P)|=4: B4(P) and list of Klein-quotient weights 2|C_P(H)|/|zz(P)|.
out:=OutputTextFile("dir2_idx4.txt",false); SetPrintFormattingStatus(out,false);
for i in [1..NrSmallGroups(64)] do
  P:=SmallGroup(64,i); zz:=Size(Centre(P));
  if zz<>4 then continue; fi;
  maxs:=MaximalSubgroups(P);
  cm:=List(maxs, M->Size(Centralizer(P,M)));
  idx4:=Filtered(List(ConjugacyClassesSubgroups(P), Elements), l->Size(l[1])=16);
  idx4:=Concatenation(idx4);
  B:=0; kle:=[];
  for H in idx4 do
    c:=Size(Centralizer(P,H));
    s:=c - Sum(Filtered([1..Length(maxs)], j->IsSubset(maxs[j],H)), j->cm[j]);
    if IsNormal(P,H) and IsElementaryAbelian(P/H) then s:=s+2*zz; Add(kle, 2*c/zz); fi;
    B:=B+s;
  od;
  AppendTo(out, i, " ", B/zz, " ", kle, " ", List(cm,x->x/zz), "\n");
od; CloseStream(out); QUIT;
