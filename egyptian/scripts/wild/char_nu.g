# char_nu.g -- for every 2-generated noncyclic group H of order p^k: nu_H(j) = #{h : h^(p^j) = 1}, j = 0..k,
# nuo(j) = same count over h outside Phi(H); also capability (IsCapable? via Epicentre trivial) and |Z(H)|.  Output: char_nu.txt "p k id [nu] capable".
os:=0; osF:=0; F:=0; nu:=0; nuo:=0;
out:=OutputTextFile("char_nu.txt",false); SetPrintFormattingStatus(out,false);
for pr in [[2,2],[2,3],[2,4],[2,5],[2,6],[3,2],[3,3],[3,4],[3,5],[5,2],[5,3],[7,2]] do
  p:=pr[1]; k:=pr[2];
  for i in [1..NrSmallGroups(p^k)] do
    H:=SmallGroup(p^k,i);
    if RankPGroup(H)<>2 then continue; fi;
    F:=FrattiniSubgroup(H);
    os:=List(Elements(H),Order); osF:=List(Difference(Elements(H),Elements(F)),Order);
    nu:=List([0..k],j->Number(os,o->o<=p^j)); nuo:=List([0..k],j->Number(osF,o->o<=p^j));
    AppendTo(out,p," ",k," ",i," ",nu," ",nuo," ",Size(Epicentre(H))=1,"\n");
  od;
od; CloseStream(out); QUIT;
