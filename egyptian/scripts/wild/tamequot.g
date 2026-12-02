# TameQuot(G,p): G/O_p(G) is a quotient of the tame group <s,t | s t s^-1 = t^p>, t of p'-order,
# i.e. has cyclic normal p'-subgroup N=<t> and s generating mod N with t^s = t^p (s t s^-1 = t^p).
TameQuot := function(G, p)
  local H, N, t, nat, s;
  H := G / PCore(G, p);
  for N in NormalSubgroups(H) do
    if IsCyclic(N) and Gcd(Size(N), p) = 1 and IsCyclic(H/N) then
      t := MinimalGeneratingSet(N); if Length(t)=0 then t:=One(H); else t:=t[1]; fi;
      nat := NaturalHomomorphismByNormalSubgroup(H, N);
      for s in H do
        if s*t*s^-1 = t^p and Size(Subgroup(Image(nat), [Image(nat, s)])) = Size(Image(nat)) then return true; fi;
      od;
    fi;
  od;
  return false;
end;
out := OutputTextFile("tamequot.txt", false); SetPrintFormattingStatus(out, false);
for n in [2..200] do
  if n = 128 then continue; fi;
  for i in [1..NrSmallGroups(n)] do
    G := SmallGroup(n, i);
    ce := SortedList(List(ConjugacyClasses(G), Size));
    AppendTo(out, n, " ", i, " ", IsNilpotentGroup(G), " ", List([2,3,5,7], p -> TameQuot(G, p)), " ", ce, "\n");
  od;
od;
CloseStream(out); QUIT;
