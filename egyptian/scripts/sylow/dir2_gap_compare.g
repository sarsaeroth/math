# Control experiment for Direction 2: among groups of equal order sharing a class-size
# multiset, which structural properties can differ?  Properties tested per prime p:
#   SylNormal (P normal), pNilp (normal p-complement), SylAbelian, SylCyclic;
# and globally: supersolvable, solvable, |Z(G)|-free check, nilpotency class (if nilpotent).
if not IsBound(MAXN) then MAXN := 500; fi;
SKIP := [256, 384];
out := OutputTextFile("dir2_gap_compare.txt", false);
SetPrintFormattingStatus(out, false);
props := ["SylNormal", "pNilp", "SylAbelian", "SylCyclic", "Supersolvable", "Solvable", "DerivedLength", "ExpG"];
counts := List(props, x -> 0);
firsts := List(props, x -> fail);
shared := 0; groups := 0;
for n in [2..MAXN] do
  if n in SKIP or IsPrimePowerInt(n) then continue; fi;
  ps := PrimeDivisors(n);
  dict := NewDictionary([1,2], true);
  for i in [1..NrSmallGroups(n)] do
    G := SmallGroup(n, i); groups := groups + 1;
    cs := SortedList(List(ConjugacyClasses(G), Size));
    syl := List(ps, p -> SylowSubgroup(G, p));
    v := [ List(syl, S -> IsNormal(G, S)),
           List(ps, p -> IsPNilpotent(G, p)),
           List(syl, IsAbelian),
           List(syl, IsCyclic),
           IsSupersolvableGroup(G),
           IsSolvableGroup(G),
           function() if IsSolvableGroup(G) then return DerivedLength(G); fi; return -1; end(),
           Exponent(G) ];
    prev := LookupDictionary(dict, cs);
    if prev = fail then AddDictionary(dict, cs, [[i, v]]);
    else
      shared := shared + 1;
      for e in prev do
        for k in [1..Length(props)] do
          if e[2][k] <> v[k] then
            counts[k] := counts[k] + 1;
            if firsts[k] = fail then firsts[k] := [n, e[1], i, Collected(cs)]; fi;
          fi;
        od;
      od;
      Add(prev, [i, v]);
    fi;
  od;
od;
AppendTo(out, "orders 2..", MAXN, " (non-prime-power, skipping ", SKIP, "): ", groups,
         " groups; ", shared, " groups share their class equation with an earlier group of same order\n");
for k in [1..Length(props)] do
  AppendTo(out, props[k], ": differing pairs ", counts[k], "; first ", firsts[k], "\n");
od;
CloseStream(out);
QUIT;
