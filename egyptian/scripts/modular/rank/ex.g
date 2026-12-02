Info1 := function(i)
  local G, cl, data, triples, Z, D;
  G := SmallGroup(256,i); cl := ConjugacyClasses(G);
  data := Collected(List(cl, c->[Size(Centralizer(G,Representative(c))), NrConjugacyClasses(Centralizer(G,Representative(c))), IsAbelian(Centralizer(G,Representative(c)))]));
  Z := Centre(G); D := DerivedSubgroup(G);
  # independent count: commuting triples / |G|
  triples := Sum(Filtered(Cartesian(cl,[1]),x->true), x->0);
  Print("256#",i," |Z|=",Size(Z)," Z=",StructureDescription(Z)," |G'|=",Size(D)," G'=",StructureDescription(D),
    " class=",NilpotencyClassOfGroup(G)," G/Z=",IdGroup(G/Z)," G/G'=",AbelianInvariants(G),
    " rank=",Sum(cl,c->NrConjugacyClasses(Centralizer(G,Representative(c)))),"\n  [|C|,k(C),abelian] mult: ",data,"\n");
end;
Indep := function(i)
  # #Hom(Z^3,G)/|G| = sum over elements a of #commuting pairs in C(a) / |G|
  local G, s, a, C;
  G := SmallGroup(256,i); s := 0;
  for a in G do C := Centralizer(G,a); s := s + Size(C)*NrConjugacyClasses(C); od;
  return s/Size(G);
end;
for i in [326,469,384,6331] do Info1(i); Print("  indep r = ", Indep(i), "\n"); od;
QUIT;
