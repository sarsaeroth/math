# Export, for M = C_p^2 x| W (W a p'-subgroup of GL(2,p), incl. W = 1), the data needed to compute the
# p-adic class profile of G = A x| M for A a coprime M-module (q not dividing p|W|), by the formula
#  #{x in Am : v_p|C_G(x)| = j}  = |A:C_A(m)| * #{a in C_A(m) : v_p |Stab_{C_M(m)}(a)| = j}.
# usage: p, QMAX, DMAXSIZE set before reading. Output dir2_char_modexp_<p>.txt (one GAP record per line).
GL2:=GL(2,p);
Ws:=Filtered(List(ConjugacyClassesSubgroups(GL2),Representative),W->Size(W) mod p<>0);
out:=OutputTextFile(Concatenation("dir2_char_modexp_",String(p),".txt"),false); SetPrintFormattingStatus(out,false);
for wi in [1..Length(Ws)] do
  W:=Ws[wi];
  if Size(W)=1 then M:=DirectProduct(CyclicGroup(IsPcGroup,p),CyclicGroup(IsPcGroup,p));
  else M:=SemidirectProduct(W,GF(p)^2); M:=Image(IsomorphismPcGroup(M)); fi;
  P:=SylowSubgroup(M,p); lines:=Filtered(AllSubgroups(P),L->Size(L)=p);
  cls:=ConjugacyClasses(M);
  # per class: size, indices of lines centralizing m, whether P centralizes m
  cinfo:=List(cls,c->[Size(c),Filtered([1..Length(lines)],i->IsSubset(Centralizer(M,Representative(c)),lines[i])),
                      IsSubset(Centralizer(M,Representative(c)),P)]);
  modl:=[];
  for q in Filtered(Primes,q->q<=QMAX and (p*Size(W)) mod q<>0) do
    mods:=IrreducibleModules(M,GF(q),0);
    for mo in mods[2] do
      if q^mo.dimension>DMAXSIZE then continue; fi;
      rho:=GroupHomomorphismByImages(M,GL(mo.dimension,q),mods[1],mo.generators);
      fixdim:=function(H) local mats; mats:=List(GeneratorsOfGroup(H),h->Image(rho,h)-One(Image(rho,h)));
        if Length(mats)=0 then return mo.dimension; fi;
        return mo.dimension-RankMat(Concatenation(List(mats,TransposedMat))); end;
      # d_m, d_{m,l}, d_{m,P} per class
      dd:=List(cls,c->[fixdim(Group(Representative(c))),
           List(lines,L->fixdim(ClosureGroup(L,Representative(c)))), fixdim(ClosureGroup(P,Representative(c)))]);
      Add(modl,rec(q:=q,dim:=mo.dimension,trivP:=fixdim(P)=mo.dimension,dd:=dd));
    od;
  od;
  AppendTo(out,rec(w:=wi,W:=Size(W),idW:=IdGroup(W),scalarfree:=0,cinfo:=cinfo,mods:=modl),"\n");
  Print(wi," ",Size(W)," ",Length(modl),"\n");
od;
CloseStream(out);
