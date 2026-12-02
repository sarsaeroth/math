# vf_frobenius.g : test Theorem F of virtfree.md.
# For a Frobenius group F = A x| H (kernel A, complement H, n = |H|),
#   Gamma1 = H * A   and   Gamma2 = F *_H F *_H ... *_H F  (n copies, common H)
# have the same Brown class equation, including element orders.
SizeScreen([4000,100]);
Read("vf_lib.g");
test := function(F, A, H)
  local n, T, e1, e2, verts, edges, i, r1, r2, s1, s2, triv;
  n := Size(H);
  triv := TrivialSubgroup(F);
  r1 := BrownData([H, A], [rec(o := 1, t := 2, E := triv, a := IdentityMapping(triv),
                                b := IdentityMapping(triv))]);
  verts := List([1..n], i -> F);
  edges := List([2..n], i -> rec(o := 1, t := i, E := H, a := IdentityMapping(H), b := IdentityMapping(H)));
  r2 := BrownData(verts, edges);
  s1 := BrownSigOrd(r1); s2 := BrownSigOrd(r2);
  Print(StructureDescription(F), " = ", StructureDescription(A), " : ", StructureDescription(H),
        "  equal(ord,chi): ", s1 = s2, "  k = ", Length(s1),
        "  nc1 = ", Collected(List(r1, r -> r.nc)), " nc2 = ", Collected(List(r2, r -> r.nc)), "\n");
  return s1 = s2;
end;
frob := function(F)
  # return [kernel, complement] if F is Frobenius, else fail (brute force on small groups)
  local N, H;
  for N in NormalSubgroups(F) do
    if Size(N) > 1 and Size(N) < Size(F) and Gcd(Size(N), Size(F)/Size(N)) = 1 then
      H := HallSubgroup(F, PrimeDivisors(Size(F)/Size(N)));
      if H <> fail and ForAll(Filtered(AsList(H), h -> not IsOne(h)),
                              h -> Size(Centralizer(N, h)) = 1) then
        return [N, H];
      fi;
    fi;
  od;
  return fail;
end;
cnt := 0; ok := 0;
for n in [6..80] do
  for i in [1..NumberSmallGroups(n)] do
    F := SmallGroup(n, i);
    fr := frob(F);
    if fr <> fail and Size(fr[2]) <= 8 then
      cnt := cnt + 1;
      if test(F, fr[1], fr[2]) then ok := ok + 1; fi;
    fi;
  od;
od;
# Frobenius group with non-abelian kernel: Heisenberg group mod 7 with complement C3
U := Group([ [[1,1,0],[0,1,0],[0,0,1]], [[1,0,0],[0,1,1],[0,0,1]] ] * One(GF(7)));
d := DiagonalMat([4,2,1] * One(GF(7)));   # a/b = b/c = 2, a/c = 4
F := Group(Concatenation(GeneratorsOfGroup(U), [d]));
iso := IsomorphismPcGroup(F);
Fp := Image(iso); A := Image(iso, U); H := Image(iso, Group(d));
cnt := cnt + 1; if test(Fp, A, H) then ok := ok + 1; fi;
Print(ok, " / ", cnt, " Frobenius groups pass\n");
