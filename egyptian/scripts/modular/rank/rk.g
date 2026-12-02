# usage: set N before reading
CEof := function(G) return SortedList(List(ConjugacyClasses(G), c->Size(G)/Size(c))); end;
Rof := function(G) return Sum(ConjugacyClasses(G), c->NrConjugacyClasses(Centralizer(G,Representative(c)))); end;
RunOrder := function(N)
  local n, ces, i, G, ce, keys, pos, out, grp, rs, j;
  n := NrSmallGroups(N); ces := [];
  for i in [1..n] do G := SmallGroup(N,i); Add(ces, CEof(G)); od;
  keys := Set(ces);
  for ce in keys do
    grp := Filtered([1..n], i->ces[i]=ce);
    if Length(grp) > 1 then
      rs := List(grp, i->Rof(SmallGroup(N,i)));
      if Length(Set(rs)) > 1 then
        Print("SPLIT ", N, " ", ce, " ", List(Set(rs), r->[r, grp{Filtered([1..Length(grp)], j->rs[j]=r)}]), "\n");
      fi;
    fi;
  od;
  Print("DONE ", N, " ", n, " groups ", Length(keys), " CEs\n");
end;
