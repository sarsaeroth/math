# For each group of order <= MAXN and p in [2,3,5,7]: is G/O_p(G) "tame type"
# (has a cyclic normal p'-subgroup with cyclic quotient)?  Check constancy on class-equation fibers.
TameType := function(G, p)
  local H, N;
  H := G / PCore(G, p);
  for N in NormalSubgroups(H) do
    if IsCyclic(N) and Gcd(Size(N), p) = 1 and IsCyclic(H/N) then return true; fi;
  od;
  return false;
end;
out := OutputTextFile("tametype.txt", false); SetPrintFormattingStatus(out, false);
for n in [2..300] do
  if n = 256 then continue; fi;
  for i in [1..NrSmallGroups(n)] do
    G := SmallGroup(n, i);
    ce := SortedList(List(ConjugacyClasses(G), Size));
    AppendTo(out, n, " ", i, " ", List([2,3,5,7], p -> TameType(G, p)), " ", ce, "\n");
  od;
od;
CloseStream(out); QUIT;
