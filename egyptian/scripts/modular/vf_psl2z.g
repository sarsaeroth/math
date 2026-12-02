# vf_psl2z.g : all reduced trees of groups with vertex groups in {C2, C3, S3} and <= 5 vertices
# (the only possibilities for a virtually free group with Brown class equation
#  {-1/6, 1/2, 1/3, 1/3}; see virtfree.md, Theorem 4), and which of them realise it.
SizeScreen([4000,100]);
Read("vf_lib.g");
S3 := SymmetricGroup(3);
C2 := Subgroup(S3, [(1,2)]); C3 := Subgroup(S3, [(1,2,3)]); T := TrivialSubgroup(S3);
grp := [C2, C3, S3]; nm := ["C2", "C3", "S3"];
# possible edge groups between labels i,j (proper in both)
edgeopts := function(i, j)
  local opts;
  opts := [T];
  if i = 3 and j = 3 then Append(opts, [C2, C3]); fi;
  return opts;
end;
# labelled trees on n vertices via Pruefer codes
pruefer := function(code, n)
  local deg, edges, x, leaf, i, u, v;
  deg := List([1..n], i -> 1);
  for x in code do deg[x] := deg[x] + 1; od;
  edges := [];
  for x in code do
    leaf := First([1..n], i -> deg[i] = 1);
    Add(edges, [leaf, x]); deg[leaf] := 0; deg[x] := deg[x] - 1;
  od;
  u := Filtered([1..n], i -> deg[i] = 1);
  Add(edges, u);
  return edges;
end;
target := SortedList([-1/6, 1/2, 1/3, 1/3]);
found := [];
for n in [1..5] do
  codes := Tuples([1..n], Maximum(n-2, 0));
  if n = 1 then trees := [[]]; else trees := List(codes, c -> pruefer(c, n)); fi;
  for tr in trees do
    for lab in Tuples([1..3], n) do
      eo := List(tr, e -> edgeopts(lab[e[1]], lab[e[2]]));
      for ch in Cartesian(eo) do
        edges := List([1..Length(tr)], k -> rec(o := tr[k][1], t := tr[k][2], E := ch[k],
                   a := IdentityMapping(ch[k]), b := IdentityMapping(ch[k])));
        res := BrownData(List(lab, i -> grp[i]), edges);
        if SortedList(List(res, r -> r.chi)) = target then
          Add(found, [List(lab, i -> nm[i]), tr, List(ch, Size), List(res, r -> [r.ord, r.chi, r.nc])]);
        fi;
      od;
    od;
  od;
od;
for f in Set(found) do Print(f, "\n"); od;
