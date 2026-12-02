# vf_lib.g : Brown class equations of graphs of finite groups (virtually free groups).
#
# A graph of groups is given as
#   verts : list of finite groups G_v
#   edges : list of records rec(o:=i, t:=j, E:=group, a:=hom E->G_i, b:=hom E->G_j)  (injective)
# The "class graph" has nodes (v, class of G_v) and edges (e, class of G_e) joining
# (o(e), class of a(c)) and (t(e), class of b(c)).  Its components are the torsion classes
# of Gamma = pi_1, and chi(C_Gamma(gamma)) = sum_nodes 1/|C_{G_v}(x)| - sum_edges 1/|C_{G_e}(c)|.
#
# BrownData returns a list of records, one per torsion class:
#   rec(ord, chi, nv, ne, b1 (of component), id (true for identity), nc ([N:C] for <gamma>), powclass)

VF_ClassIndexer := function(G)
  local cl, elts, idx, i, x;
  cl := ConjugacyClasses(G);
  elts := AsSSortedList(G);
  idx := [];
  for i in [1..Length(cl)] do
    for x in AsList(cl[i]) do
      idx[PositionSorted(elts, x)] := i;
    od;
  od;
  return rec(cl := cl, elts := elts, idx := idx,
             ci := x -> idx[PositionSorted(elts, x)],
             csize := List(cl, Size), ord := Size(G),
             reps := List(cl, Representative));
end;

VF_Find := function(par, i)
  while par[i] <> i do i := par[i]; od;
  return i;
end;

BrownData := function(verts, edges)
  local inds, offs, n, par, v, e, ie, c, x, i, j, ri, rj, comp, roots, res,
        node2comp, r, termv, terme, nvc, nec, k, cnt, o, pw, ords, chi, nc, root;
  inds := List(verts, VF_ClassIndexer);
  offs := [0];
  for v in [1..Length(verts)] do Add(offs, offs[v] + Length(inds[v].cl)); od;
  n := offs[Length(offs)];
  par := [1..n];
  terme := List([1..n], i -> 0);   # edge terms accumulated at a node, merged later
  nec := List([1..n], i -> 0);
  for e in edges do
    ie := VF_ClassIndexer(e.E);
    for c in [1..Length(ie.cl)] do
      x := ie.reps[c];
      i := offs[e.o] + inds[e.o].ci(Image(e.a, x));
      j := offs[e.t] + inds[e.t].ci(Image(e.b, x));
      ri := VF_Find(par, i); rj := VF_Find(par, j);
      if ri <> rj then par[ri] := rj; fi;
      terme[i] := terme[i] + ie.csize[c] / ie.ord;
      nec[i] := nec[i] + 1;
    od;
  od;
  roots := [];
  node2comp := [];
  for i in [1..n] do
    r := VF_Find(par, i);
    k := Position(roots, r);
    if k = fail then Add(roots, r); k := Length(roots); fi;
    node2comp[i] := k;
  od;
  res := List(roots, r -> rec(chi := 0, nv := 0, ne := 0, ord := 0, id := false, rep := 0));
  for v in [1..Length(verts)] do
    for c in [1..Length(inds[v].cl)] do
      i := offs[v] + c;
      k := node2comp[i];
      res[k].chi := res[k].chi + inds[v].csize[c] / inds[v].ord - terme[i];
      res[k].nv := res[k].nv + 1;
      res[k].ne := res[k].ne + nec[i];
      if res[k].rep = 0 then
        res[k].rep := [v, c];
        res[k].ord := Order(inds[v].reps[c]);
        res[k].id := IsOne(inds[v].reps[c]);
      fi;
    od;
  od;
  # power data: for each class, the set of classes of gamma^j, gcd(j,ord)=1 -> [N:C] = phi(n)/#distinct
  for k in [1..Length(res)] do
    v := res[k].rep[1]; x := inds[v].reps[res[k].rep[2]];
    o := res[k].ord;
    pw := Set(Filtered([1..Maximum(o,1)], j -> Gcd(j, o) = 1),
              j -> node2comp[offs[v] + inds[v].ci(x^j)]);
    res[k].nc := Phi(o) / Length(pw);
    # classes of prime powers x^p, recorded as component index
    res[k].pows := List(Filtered(PrimeDivisors(Maximum(o,2)), p -> o mod p = 0),
                        p -> [p, node2comp[offs[v] + inds[v].ci(x^p)]]);
    res[k].b1 := res[k].ne - res[k].nv + 1;
  od;
  return res;
end;

# amalgam A *_C B: C a subgroup of A, psi : C -> B injective
BrownAmalgam := function(A, B, C, psi)
  return BrownData([A, B], [rec(o := 1, t := 2, E := C,
                     a := IdentityMapping(C), b := psi)]);
end;

# HNN: G, H <= G, psi : H -> G injective
BrownHNN := function(G, H, psi)
  return BrownData([G], [rec(o := 1, t := 1, E := H,
                     a := IdentityMapping(H), b := psi)]);
end;

# signature string: sorted list of [ord, chi, nc]
BrownSig := function(res)
  return SortedList(List(res, r -> [r.chi]));
end;
BrownSigOrd := function(res)
  return SortedList(List(res, r -> [r.ord, r.chi]));
end;
BrownSigNC := function(res)
  return SortedList(List(res, r -> [r.ord, r.chi, r.nc]));
end;
