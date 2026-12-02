# dir2_order192.g -- the order-192 family (Example 192 / Lemma F in the paper).
# Checks: exactly 36 groups of order 192 have class-size multiset 1^4 2^6 4^8 8^6 12^4 24^2;
# none of them has a normal Sylow 2-subgroup; no group of order 192 with normal Sylow 2 has the same
# 2-adic profile (N_{=2^j})_j; structure n_2 = 3, |O_2| = 32, G/O_2 = S3, Z = C2^2, |G'| = 24;
# Lemma F: 96 elements have class size divisible by |G:P| = 3, more than |P| = 64.
# Usage: gap -q dir2_order192.g
target := [1,1,1,1,2,2,2,2,2,2,4,4,4,4,4,4,4,4,8,8,8,8,8,8,12,12,12,12,24,24];
prof := function(G)   # 2-adic profile: number of elements with class size of exact 2-part 2^j
  local cl, v;
  cl := ConjugacyClasses(G); v := List([0..6], j -> 0);
  Perform(cl, function(c) local s; s := Size(c); v[PValuation(s,2)+1] := v[PValuation(s,2)+1] + s; end);
  return v;
end;
fam := []; normprofs := [];
for i in [1..NrSmallGroups(192)] do
  G := SmallGroup(192, i);
  if SortedList(List(ConjugacyClasses(G), Size)) = target then Add(fam, i); fi;
  if IsNormal(G, SylowSubgroup(G, 2)) then AddSet(normprofs, prof(G)); fi;
od;
Print("family size: ", Length(fam), "\nids: ", fam, "\n");
ok := true;
for i in fam do
  G := SmallGroup(192, i); P := SylowSubgroup(G, 2); O := PCore(G, 2);
  F := Sum(Filtered(ConjugacyClasses(G), c -> Size(c) mod 3 = 0), Size);
  if IsNormal(G, P) or Index(G, Normalizer(G, P)) <> 3 or Size(O) <> 32
     or IdGroup(G/O) <> [6,1] or IdGroup(Centre(G)) <> [4,2] or Size(DerivedSubgroup(G)) <> 24
     or F <> 96 or prof(G) in normprofs then
    ok := false; Print("unexpected: ", i, "\n");
  fi;
od;
Print("all structural checks pass: ", ok, "\n");
QUIT;
