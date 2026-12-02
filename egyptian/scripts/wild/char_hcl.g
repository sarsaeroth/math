# char_hcl.g -- class data of every 2-generated group H of order p^k (candidates for G/Z(G)):
# line "p k id capable [[|C_H(h)|, o(h), #classes with this pair], ...]" (identity excluded).
out:=OutputTextFile("char_hcl.txt",false); SetPrintFormattingStatus(out,false);
for pr in [[2,2],[2,3],[2,4],[2,5],[2,6],[3,2],[3,3],[3,4],[3,5],[5,2],[5,3],[7,2]] do
  p:=pr[1]; k:=pr[2];
  for i in [1..NrSmallGroups(p^k)] do
    H:=SmallGroup(p^k,i);
    if RankPGroup(H)<>2 then continue; fi;
    L:=List(Filtered(ConjugacyClasses(H),c->Order(Representative(c))>1),
            c->[Size(Centralizer(H,Representative(c))),Order(Representative(c))]);
    AppendTo(out,p," ",k," ",i," ",Size(Epicentre(H))=1," ",Collected(L),"\n");
  od;
od; CloseStream(out); QUIT;
