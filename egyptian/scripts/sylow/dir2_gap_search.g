# Direction 2: search SmallGroups for pairs of groups of equal order with the same
# class-size multiset but different Sylow-p normality for some prime p.
# Usage: gap -q dir2_gap_search.g   (edit MAXN / SKIP below)
if not IsBound(STARTN) then STARTN := 2; fi;
MAXN := 1000;
SKIP := [256, 384, 512, 576, 640, 768, 864, 896, 960];
out := OutputTextFile("dir2_gap_results.txt", STARTN > 2);
SetPrintFormattingStatus(out, false);
for n in [STARTN..MAXN] do
  if n in SKIP then
    AppendTo(out, "SKIPPED ", n, "\n");
    continue;
  fi;
  ps := PrimeDivisors(n);
  tab := rec();
  dict := NewDictionary([1,2], true);
  for i in [1..NrSmallGroups(n)] do
    G := SmallGroup(n, i);
    if not IsPcGroup(G) and IsSolvableGroup(G) then G := Image(IsomorphismPcGroup(G)); fi;
    cs := SortedList(List(ConjugacyClasses(G), Size));
    nv := List(ps, p -> IsNormal(G, SylowSubgroup(G, p)));
    prev := LookupDictionary(dict, cs);
    if prev = fail then
      AddDictionary(dict, cs, [[i, nv]]);
    else
      for e in prev do
        if e[2] <> nv then
          AppendTo(out, "FOUND n=", n, " ids ", e[1], " ", i, " primes ", ps,
                   " normal ", e[2], " vs ", nv, " classsizes ", Collected(cs), "\n");
        fi;
      od;
      Add(prev, [i, nv]);
    fi;
  od;
  AppendTo(out, "done ", n, "\n");
od;
CloseStream(out);
QUIT;
