# Two-level Egyptian array of D(G) with T-eigenvalues.
# For each group SmallGroup(n,i), each class x: |C(x)|, |x|, and for each rho in Irr C(x):
#   dim rho and theta exponent k with theta = rho(x)/rho(1) = E(|x|)^k.
# Output line: n i [ [ cx, ox, [ [d,k], ... ] ], ... ]
# usage: (echo "lo:=1;; hi:=100;; tag:=\"a\";;"; cat sm_array.g) | gap -q
ThetaExp:=function(v,o) local k; for k in [0..o-1] do if E(o)^k=v then return k; fi; od; Error("no root"); end;
BlockData:=function(G,x) local C,T,cls,pos,o,res,chi;
  C:=Centralizer(G,x); T:=CharacterTable(C); o:=Order(x);
  cls:=ConjugacyClasses(T);
  pos:=PositionProperty(cls,c->x in c);
  res:=List(Irr(T),chi->[chi[1],ThetaExp(chi[pos]/chi[1],o)]);
  Sort(res);
  return [Size(C),o,res];
end;
out:=OutputTextFile(Concatenation("sm_data/arr_",tag,".txt"),false); SetPrintFormattingStatus(out,false);
for n in [lo..hi] do
  if n in skip then continue; fi;
  for i in [1..NrSmallGroups(n)] do
    G:=SmallGroup(n,i);
    if not IsPcGroup(G) and IsSolvableGroup(G) then G:=Image(IsomorphismPcGroup(G)); fi;
    B:=List(ConjugacyClasses(G),c->BlockData(G,Representative(c)));
    AppendTo(out,n," ",i," ",B,"\n");
  od;
od; CloseStream(out); QUIT;
