# vf_amalgams.g : enumerate reduced amalgams A *_C B (C proper in A and in B, C may be trivial),
# |A|,|B| <= VF_MAXN, up to equivalence (Aut(A) x Aut(B) and swapping the factors), and print
# their Brown class equations.
# Usage: gap -q -b vf_lib.g vf_amalgams.g  with VF_MAXN, VF_OUT bound beforehand.

SizeScreen([4000,100]);
if not IsBound(VF_MAXN) then VF_MAXN := 12; fi;
if not IsBound(VF_OUT) then VF_OUT := "vf_amalgams.txt"; fi;

# per-group data: Aut group, subgroup classes up to Aut, stabilisers
VF_GroupData := function(G)
  local aut, ccs, reps, n, cls, act, orb, i, j, a, H, K, done, data, stab, found, gensH;
  aut := AutomorphismGroup(G);
  ccs := ConjugacyClassesSubgroups(G);
  reps := List(ccs, Representative);
  n := Length(reps);
  # which ccs index contains subgroup K
  found := function(K)
    local i;
    for i in [1..n] do
      if Size(reps[i]) = Size(K) and K in ccs[i] then return i; fi;
    od;
    Error("not found");
  end;
  done := List([1..n], i -> false);
  data := [];
  for i in [1..n] do
    if not done[i] then
      # orbit of class i under Aut(G)
      orb := [i]; j := 1;
      while j <= Length(orb) do
        for a in GeneratorsOfGroup(aut) do
          K := found(Image(a, reps[orb[j]]));
          if not K in orb then Add(orb, K); fi;
        od;
        j := j + 1;
      od;
      for j in orb do done[j] := true; od;
      H := reps[i];
      if Size(H) < Size(G) then
        stab := Stabilizer(aut, H, function(S, a) return Image(a, S); end);
        gensH := GeneratorsOfGroup(H);
        Add(data, rec(H := H, id := IdGroup(H), cl := i,
          restr := List(GeneratorsOfGroup(stab), s ->
                     GroupHomomorphismByImages(H, H, gensH, List(gensH, g -> Image(s, g))))));
      fi;
    fi;
  od;
  return rec(G := G, aut := aut, subs := data);
end;

VF_Abel := function(A, B, C, psi)
  local hA, hB, QA, QB, DP, e1, e2, N;
  hA := NaturalHomomorphismByNormalSubgroup(A, DerivedSubgroup(A));
  hB := NaturalHomomorphismByNormalSubgroup(B, DerivedSubgroup(B));
  QA := Image(hA); QB := Image(hB);
  DP := DirectProduct(QA, QB);
  e1 := Embedding(DP, 1); e2 := Embedding(DP, 2);
  N := Subgroup(DP, List(GeneratorsOfGroup(C), c ->
         Image(e1, Image(hA, c)) * Image(e2, Image(hB, Image(psi, c)))^-1));
  return AbelianInvariants(FactorGroup(DP, N));
end;

VF_Gluings := function(dA, sA, dB, sB, same)
  # returns list of injective psi : sA.H -> sB.H up to equivalence
  local C, D, iso0, autC, nice, P, gC, RA, RB, dcs, out, kept, r, th, inv, ok, k;
  C := sA.H; D := sB.H;
  iso0 := IsomorphismGroups(C, D);
  if Size(C) = 1 then
    return [GroupHomomorphismByImages(C, D, [], [])];
  fi;
  autC := AutomorphismGroup(C);
  nice := IsomorphismPermGroup(autC);
  P := Image(nice);
  gC := GeneratorsOfGroup(C);
  RA := Subgroup(P, List(sA.restr, f -> Image(nice, f)));
  RB := Subgroup(P, List(sB.restr, f ->
          Image(nice, GroupHomomorphismByImages(C, C, gC,
             List(gC, g -> PreImagesRepresentative(iso0, Image(f, Image(iso0, g)))))) ));
  dcs := DoubleCosets(P, RA, RB);
  out := [];
  if not same then
    for k in dcs do
      th := PreImagesRepresentative(nice, Representative(k));
      Add(out, th * iso0);
    od;
    return out;
  fi;
  # same group, same subgroup: iso0 is an automorphism of C; dedupe psi ~ psi^-1
  kept := [];
  for k in dcs do
    r := Representative(k);
    inv := Image(nice, Inverse(PreImagesRepresentative(nice, r) * iso0)) ;
    ok := true;
    for th in kept do
      if inv in th then ok := false; break; fi;
    od;
    if ok then Add(kept, k); fi;
  od;
  for k in kept do
    Add(out, PreImagesRepresentative(nice, Representative(k)) * iso0);
  od;
  return out;
end;

VF_RunAmalgams := function()
  local ids, gd, a, b, dA, dB, sA, sB, psis, psi, res, cnt, n, i, ia, ib, same, line, str;
  ids := [];
  for n in [2..VF_MAXN] do
    for i in [1..NumberSmallGroups(n)] do Add(ids, [n, i]); od;
  od;
  gd := List(ids, x -> VF_GroupData(SmallGroup(x)));
  PrintTo(VF_OUT, "");
  cnt := 0;
  for ia in [1..Length(ids)] do
    for ib in [ia..Length(ids)] do
      dA := gd[ia]; dB := gd[ib];
      for a in [1..Length(dA.subs)] do
        for b in [1..Length(dB.subs)] do
          sA := dA.subs[a]; sB := dB.subs[b];
          if sA.id = sB.id and not (ia = ib and b < a) then
            same := (ia = ib and a = b);
            psis := VF_Gluings(dA, sA, dB, sB, same);
            for i in [1..Length(psis)] do
              psi := psis[i];
              res := BrownAmalgam(dA.G, dB.G, sA.H, psi);
              cnt := cnt + 1;
              str := String([ids[ia], ids[ib], sA.id, a, b, i,
                     VF_Abel(dA.G, dB.G, sA.H, psi),
                     BrownSigNC(res),
                     First(res, r -> r.id).chi,
                     List(res, r -> r.b1)]);
              RemoveCharacters(str, " ");
              AppendTo(VF_OUT, str, "\n");
            od;
          fi;
        od;
      od;
    od;
    Print(ids[ia], " done, total ", cnt, "\n");
  od;
  return cnt;
end;
