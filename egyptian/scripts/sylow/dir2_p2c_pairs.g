PRIMES:=[3,5,7,11,13];
data := function(p)
  local G, cls, res, T, els, r, f, one, fix, V;
  G := GL(2,p); one := One(G);
  cls := List(ConjugacyClassesSubgroups(G), Representative);
  cls := Filtered(cls, T -> Size(T) mod p <> 0);
  res := [];
  for T in cls do
    r := 0; f := 0;
    for els in Elements(T) do
      if els <> one then
        if RankMat(els - one) = 1 then r := r+1; else f := f+1; fi;
      fi;
    od;
    fix := ForAny(Filtered(Elements(GF(p)^2), v->not IsZero(v)), v->ForAll(GeneratorsOfGroup(T), g->v*g=v));
    Add(res, rec(s:=Size(T), r:=r, f:=f, fix:=fix, id:=StructureDescription(T)));
  od;
  return res;
end;
for p in PRIMES do
  D := data(p);
  Print("p=",p," classes ",Length(D),"\n");
  cnt:=0; cntQ:=0; for H in Filtered(D, x->not x.fix and x.f>=1 and x.r>=1) do
    for Gt in Filtered(D, x->x.s>=2 and x.s < H.s) do
      sC := H.s/Gt.s;
      if H.f >= sC*Gt.f and H.f - sC*Gt.f < sC*(1/p^2 + Gt.r/p) then
        cnt:=cnt+1; Print("DATA ",p," ",H.s," ",H.r," ",H.f," ",Gt.s," ",Gt.r," ",Gt.f,"\n"); if Gt.r=0 and IsInt(sC) then cntQ:=cntQ+1; fi; if true then Print("  TH=",H.id," (s,r,f)=",[H.s,H.r,H.f],"  TG=",Gt.id," (t,r,f,fix)=",[Gt.s,Gt.r,Gt.f,Gt.fix]," sC=",sC,"\n"); fi;
      fi;
    od;
  od;
  Print("p=",p," survivors ",cnt,"  of which rG=0 & sC integer: ",cntQ,"\n");
od;
QUIT;
