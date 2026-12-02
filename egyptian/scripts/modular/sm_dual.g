# Naidu's construction (Categorical Morita equivalence..., Remark 6.4(iii); Cor. 5.9 with mu=1):
# for G = H x| K with H abelian normal, G' = Hhat x| K (contragredient action) has D(G') ~ D(G) braided.
# For every group of order n in [lo..hi], every abelian normal H with a complement K, compute IdGroup(G').
# Output lines: n i |H| j   (j = id of G'), only when j <> i.
DualGroup:=function(G,H,K) local gens,m,elts,coord,v,x,c,Hd,hg,aut,hom,imgs,k,a,j,i,e;
  gens:=IndependentGeneratorsOfAbelianGroup(H); m:=List(gens,Order);
  coord:=NewDictionary(One(H),true);
  for v in IteratedListOfTuples(List(m,x->[0..x-1])) do
    x:=Product([1..Length(m)],i->gens[i]^v[i],One(H)); AddDictionary(coord,x,v); od;
  Hd:=AbelianGroup(IsPcGroup,m); hg:=GeneratorsOfGroup(Hd);
  # make sure hg are of orders m in order
  if List(hg,Order)<>m then Hd:=DirectProduct(List(m,CyclicGroup)); hg:=List([1..Length(m)],i->Image(Embedding(Hd,i),MinimalGeneratingSet(CyclicGroup(m[i]))[1])); fi;
  imgs:=[];
  for k in GeneratorsOfGroup(K) do
    # A[j][l] = exponent of h_l in k^-1 h_j k
    a:=List(gens,h->LookupDictionary(coord,h^k));
    # (k.chi_i)(h_j) = chi_i(k^-1 h_j k) = E(m_i)^{a[j][i]} = E(m_j)^{c_ij}, c_ij = a[j][i]*m_j/m_i
    Add(imgs,GroupHomomorphismByImages(Hd,Hd,hg,List([1..Length(m)],i->Product([1..Length(m)],j->hg[j]^(a[j][i]*m[j]/m[i]),One(Hd)))));
  od;
  hom:=GroupHomomorphismByImages(K,AutomorphismGroup(Hd),GeneratorsOfGroup(K),imgs);
  if hom=fail then hom:=GroupHomomorphismByImages(K,AutomorphismGroup(Hd),GeneratorsOfGroup(K),List(imgs,Inverse)); fi;
  return SemidirectProduct(K,hom,Hd);
end;
IteratedListOfTuples:=function(L) return Cartesian(L); end;
out:=OutputTextFile(Concatenation("sm_data/dual_",tag,".txt"),false); SetPrintFormattingStatus(out,false);
for n in [lo..hi] do
  if n in skip then continue; fi;
  for i in [1..NrSmallGroups(n)] do
    G:=SmallGroup(n,i); if IsSolvableGroup(G) and not IsPcGroup(G) then G:=Image(IsomorphismPcGroup(G)); fi;
    res:=[];
    for H in Filtered(NormalSubgroups(G),IsAbelian) do
      if Size(H)=1 or Size(H)=n then continue; fi;
      for K in ComplementClassesRepresentatives(G,H) do
        j:=IdGroup(DualGroup(G,H,K))[2];
        if j<>i then AddSet(res,[Size(H),j]); fi;
      od;
    od;
    for r in res do AppendTo(out,n," ",i," ",r[1]," ",r[2],"\n"); od;
  od;
od; CloseStream(out); QUIT;
