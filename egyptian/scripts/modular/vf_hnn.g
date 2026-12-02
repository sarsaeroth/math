# vf_hnn.g : HNN extensions G *_H (t h t^-1 = psi(h), psi : H -> K <= G) of SmallGroups |G| <= VF_MAXN.
# H runs over conjugacy-class representatives of subgroups (H = G allowed: G x|_psi Z),
# K over class representatives isomorphic to H, psi over Iso(H,K) modulo Inn(H) (right) and
# N_G(K) (left).  This over-counts isomorphism classes (Aut(G), t -> t^-1 not quotiented), which
# only produces "explained" collisions (same finite data).
SizeScreen([4000,100]);
if not IsBound(VF_MAXN) then VF_MAXN := 12; fi;
if not IsBound(VF_OUT) then VF_OUT := "vf_hnn.txt"; fi;

VF_HNNAbel := function(G, H, psi)
  local h, Q, rels;
  # Gamma^ab = (G^ab x Z) / <h - psi(h)>
  h := NaturalHomomorphismByNormalSubgroup(G, DerivedSubgroup(G));
  Q := Image(h);
  rels := Subgroup(Q, List(GeneratorsOfGroup(H), x -> Image(h, x) * Image(h, Image(psi, x))^-1));
  return Concatenation(AbelianInvariants(FactorGroup(Q, rels)), [0]);
end;

VF_RunHNN := function()
  local n, i, G, reps, H, K, iso0, autH, nice, P, L, R, gH, dcs, d, psi, res, str, cnt, NK;
  PrintTo(VF_OUT, "");
  cnt := 0;
  for n in [2..VF_MAXN] do
    for i in [1..NumberSmallGroups(n)] do
      G := SmallGroup(n, i);
      reps := List(ConjugacyClassesSubgroups(G), Representative);
      for H in reps do
        for K in Filtered(reps, K -> Size(K) = Size(H) and IdGroup(K) = IdGroup(H)) do
          iso0 := IsomorphismGroups(H, K);
          if Size(H) = 1 then
            dcs := [GroupHomomorphismByImages(H, K, [], [])];
          else
            autH := AutomorphismGroup(H);
            nice := IsomorphismPermGroup(autH);
            P := Image(nice);
            gH := GeneratorsOfGroup(H);
            L := Subgroup(P, List(GeneratorsOfGroup(H), h -> Image(nice, ConjugatorAutomorphism(H, h))));
            NK := Normalizer(G, K);
            R := Subgroup(P, List(GeneratorsOfGroup(NK), g -> Image(nice,
                    GroupHomomorphismByImages(H, H, gH,
                      List(gH, x -> PreImagesRepresentative(iso0, Image(iso0, x)^g))))));
            dcs := List(DoubleCosets(P, L, R), d -> PreImagesRepresentative(nice, Representative(d)) * iso0);
          fi;
          for psi in dcs do
            res := BrownHNN(G, H, psi);
            cnt := cnt + 1;
            str := String([[n, i], [n, i], IdGroup(H), IdGroup(K), 0, cnt,
                           VF_HNNAbel(G, H, psi), BrownSigNC(res),
                           First(res, r -> r.id).chi, List(res, r -> r.b1)]);
            RemoveCharacters(str, " ");
            AppendTo(VF_OUT, str, "\n");
          od;
        od;
      od;
    od;
    Print(n, " done ", cnt, "\n");
  od;
  return cnt;
end;
