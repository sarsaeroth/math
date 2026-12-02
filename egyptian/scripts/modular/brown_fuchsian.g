# brown_fuchsian.g : Brown's class equation for finite-index subgroups H of Fuchsian / Hecke /
# Euclidean triangle groups G, checked against b1(H) computed by Reidemeister-Schreier.
#
# G cocompact on X = H^2 or E^2 (contractible):  chi(H\X) = 2 - b1(H)   (closed orientable surface)
# G with cusps (free product of cyclics), X = Bass-Serre tree / spine: chi(H\X) = 1 - b1(H).
# Class side: identity -> [G:H] chi(G); every non-trivial torsion element of H is H-conjugate to
# a unique power x_i^(k) of a cone generator of a unique cone point of H; centralizer = stabilizer
# (cyclic of order m/|orbit|). So a <x_i>-orbit of size k on G/H with m_i/k = n > 1 gives
# (n-1) classes with centralizer C_n, i.e. contributes (n-1)/n.
#
BrownCheck := function(name, G, ell, ords, chiG, compact, maxidx)
  local L, H, hom, n, lhs, rhs, i, o, k, bad, ai, b1, cnt;
  L := LowIndexSubgroupsFpGroup(G, maxidx);
  bad := 0; cnt := 0;
  for H in L do
    hom := FactorCosetAction(G, H);
    n := Index(G, H);
    lhs := n * chiG;
    for i in [1..Length(ell)] do
      for o in CycleLengths(Image(hom, ell[i]), [1..n]) do
        k := ords[i] / o;
        if k > 1 then lhs := lhs + (k-1)/k; fi;
      od;
    od;
    ai := AbelianInvariants(H);
    b1 := Number(ai, x -> x = 0);
    if compact then rhs := 2 - b1; else rhs := 1 - b1; fi;
    cnt := cnt + 1;
    if lhs <> rhs then bad := bad + 1; Print("BAD ", name, " index ", n, " lhs ", lhs, " rhs ", rhs, "\n"); fi;
  od;
  Print(name, ": ", cnt, " subgroups of index <= ", maxidx, ", mismatches: ", bad, "\n");
end;

F := FreeGroup("x","y");; x := F.1;; y := F.2;;
# triangle groups Delta(l,m,n) = <x,y | x^l, y^m, (xy)^n>, chi = 1/l+1/m+1/n-1, cocompact on H^2 or E^2
for t in [[2,3,7],[2,3,8],[2,4,5],[2,3,6],[2,4,4],[3,3,3],[3,3,4],[2,5,5],[4,4,4]] do
  G := F/[x^t[1], y^t[2], (x*y)^t[3]];;
  BrownCheck(Concatenation("Delta", String(t)), G, [G.1, G.2, (G.1*G.2)^-1], t,
             1/t[1]+1/t[2]+1/t[3]-1, true, 14);
od;
# Hecke groups H_q = C2 * Cq (cusped), chi = 1/2 + 1/q - 1, X = Bass-Serre tree
for q in [3,4,5,6,7,8,10,12] do
  G := F/[x^2, y^q];;
  BrownCheck(Concatenation("Hecke", String(q)), G, [G.1, G.2], [2, q], 1/2+1/q-1, false, 10);
od;
# a few more signatures
F4 := FreeGroup("a","b","c");; a := F4.1;; b := F4.2;; c := F4.3;;
G := F4/[c^3, Comm(a,b)*c];;     # (1; 3; 0), chi = -(1-1/3)... = 2-2-2/3 = -2/3
BrownCheck("Sig(1;3)", G, [G.3], [3], -2/3, true, 7);
F5 := FreeGroup("u","v","w");; u := F5.1;; v := F5.2;; w := F5.3;;
G := F5/[u^2, v^2, w^2];;         # C2*C2*C2 = (0; 2,2,2; 1 cusp), chi = 3/2 - 2 = -1/2
BrownCheck("C2*C2*C2", G, [G.1, G.2, G.3], [2,2,2], -1/2, false, 7);
G := F5/[u^2, v^2, w^2, (u*v*w)^3];;   # (0; 2,2,2,3), chi = 2 - 3/2 - 2/3 = -1/6
BrownCheck("Sig(0;2,2,2,3)", G, [G.1, G.2, G.3, (G.1*G.2*G.3)^-1], [2,2,2,3], -1/6, true, 9);
QUIT;
