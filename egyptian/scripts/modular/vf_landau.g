Read("vf_lib.g");
Aff := function(M, p) local X; X := IdentityMat(3, GF(p)); X{[1,2]}{[1,2]} := M*One(GF(p)); return X; end;
Tr := function(v, p) local X; X := IdentityMat(3, GF(p)); X{[1,2]}[3] := v*One(GF(p)); return X; end;
Run := function(p, ma, mb, mc)
  local amb, A, B, E, iso, Ap, Bp, Ep, res, inc, eg;
  eg := [Tr([1,0],p), Tr([0,1],p)];
  if mc <> fail then Add(eg, Aff(mc,p)); fi;
  E := Group(eg);
  A := Group(Tr([1,0],p), Tr([0,1],p), Aff(ma,p));
  B := Group(Tr([1,0],p), Tr([0,1],p), Aff(mb,p));
  amb := Group(Concatenation(GeneratorsOfGroup(A), GeneratorsOfGroup(B)));
  iso := IsomorphismPermGroup(amb);
  Ap := Image(iso, A); Bp := Image(iso, B); Ep := Image(iso, E);
  inc := function(H) return GroupHomomorphismByImages(Ep, H, GeneratorsOfGroup(Ep), GeneratorsOfGroup(Ep)); end;
  res := BrownData([Ap, Bp], [rec(o:=1, t:=2, E:=Ep, a:=inc(Ap), b:=inc(Bp))]);
  Print("p=", p, " |A|=", Size(Ap), " |B|=", Size(Bp), " |E|=", Size(Ep), " k=", Length(res), " M=",
        SortedList(List(res, r -> r.chi)), " ords=", SortedList(List(res, r->r.ord)), "\n");
end;
for p in [5,7,11,13] do
  Print("C3*C3: "); Run(p, [[0,-1],[1,-1]], [[1,-3],[1,-2]], fail);
  Print("SL2Z : "); Run(p, [[0,-1],[1,0]], [[0,-1],[1,1]], [[-1,0],[0,-1]]);
od;
QUIT;
