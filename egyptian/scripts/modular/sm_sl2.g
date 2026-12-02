# SL2(Z) side.  X = G-orbits of commuting pairs (a,b).  s:(a,b)->(b,a^-1), t:(a,b)->(a,ab).
# Claim to test (Bantay / Coste-Gannon-Ruelle; K?): the modular representation of D(G) is the permutation rep on X.
# For G = SmallGroup(n,i): build P=<s,t> <= Sym(X), check |X| = rank, order(t) = exp(G),
# decompose the permutation character of P into irreducibles (these are irreps of SL2(Z/N), N=exp G),
# report: |X|, |P|, #orbits (trivial mult), sum m^2 (commutant dim), list of [dim, mult, T-spectrum of irrep].
SL2Data:=function(n,i) local G,el,pairs,orb,X,pos,s,t,P,ct,pc,irr,res,chi,m,tcl,ord,spec,k,j,o,x,ev,phi;
  G:=SmallGroup(n,i);
  el:=AsList(G);
  pairs:=Concatenation(List(el,a->List(Filtered(el,b->a*b=b*a),b->[a,b])));
  orb:=OrbitsDomain(G,pairs,OnPairs);
  pos:=NewDictionary(pairs[1],true);
  for k in [1..Length(orb)] do for x in orb[k] do AddDictionary(pos,x,k); od; od;
  X:=List(orb,o->o[1]);
  s:=PermList(List(X,p->LookupDictionary(pos,[p[2],p[1]^-1])));
  t:=PermList(List(X,p->LookupDictionary(pos,[p[1],p[1]*p[2]])));
  P:=Group(s,t);
  ct:=CharacterTable(P);
  pc:=PermutationCharacter(P,Stabilizer(P,1));   # not transitive in general: build directly
  pc:=ClassFunction(ct,List(ConjugacyClasses(ct),c->NrMovedPoints(())+Length(X)-NrMovedPoints(Representative(c))));
  irr:=Irr(ct);
  res:=[];
  tcl:=PositionProperty(ConjugacyClasses(ct),c->t in c);
  o:=Order(t);
  for chi in irr do
    m:=ScalarProduct(pc,chi);
    if m>0 then
      # T-spectrum of chi: multiplicities of eigenvalue E(o)^j of chi(t)
      phi:=List([0..o-1],j->ScalarProduct(CharacterTable(CyclicGroup(o)),
           ClassFunction(CharacterTable(CyclicGroup(o)),List([0..o-1],k->0)),
           ClassFunction(CharacterTable(CyclicGroup(o)),List([0..o-1],k->0))));
      spec:=List([0..o-1],j->Sum([0..o-1],k->chi[PositionProperty(ConjugacyClasses(ct),c->t^k in c)]*E(o)^(-j*k))/o);
      Add(res,[chi[1],m,spec]);
    fi;
  od;
  return rec(n:=n,i:=i,X:=Length(X),P:=Size(P),N:=Exponent(G),ordt:=o,orbits:=Length(Orbits(P,[1..Length(X)])),
    comm:=Sum(res,r->r[2]^2),dec:=res, s:=s, t:=t);
end;
