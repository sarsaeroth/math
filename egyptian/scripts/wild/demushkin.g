# 2-groups G realizable over Q_2  <=>  exist a,b,c generating G with a^2*b^4*Comm(b,c) = 1.
IsQ2Realizable := function(G)
  local els, sq, b, c, w, r, a, roots, Phi, nat, Q;
  if RankPGroup(G) > 3 then return false; fi;
  els := AsList(G);
  sq := rec();  # square roots: map element -> list
  roots := List(els, x -> []);
  for a in els do Add(roots[Position(els, a^2)], a); od;
  Phi := FrattiniSubgroup(G); nat := NaturalHomomorphismByNormalSubgroup(G, Phi); Q := Image(nat);
  for b in els do for c in els do
    w := (b^4*Comm(b,c))^-1;
    for a in roots[Position(els, w)] do
      if Size(Subgroup(Q, [Image(nat,a), Image(nat,b), Image(nat,c)])) = Size(Q) then return true; fi;
    od;
  od; od;
  return false;
end;
out:=OutputTextFile("q2_profiles.txt",false); SetPrintFormattingStatus(out,false);
for N in [1..6] do
  for i in [1..NrSmallGroups(2^N)] do
    G:=SmallGroup(2^N,i);
    ce:=SortedList(List(ConjugacyClasses(G),x->Size(Centralizer(G,Representative(x)))));
    AppendTo(out,N," ",i," ",RankPGroup(G)," ",IsQ2Realizable(G)," ",ce,"\n");
  od;
od; CloseStream(out); QUIT;
