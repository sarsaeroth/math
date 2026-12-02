# Theorem B check: |G|_q = q  =>  (G has normal q-complement  <=>  #{x : q | |x^G|} < |G|/q).
# Also test F: P normal => #{x : |G:P| divides |x^G|} < |P|.
# Output per (group, prime): n i p |G|_p normal(P) qnil(p) cntB cntF
# usage: (echo "lo:=2;; hi:=500;;"; cat dir2_qcomp.g) | gap -q
out:=OutputTextFile(Concatenation("dir2_qcomp_",String(lo),"_",String(hi),".txt"),false); SetPrintFormattingStatus(out,false);
for n in [lo..hi] do
  if IsPrimePowerInt(n) or n in [768] then continue; fi;
  for i in [1..NrSmallGroups(n)] do
    G:=SmallGroup(n,i);
    cl:=List(ConjugacyClasses(G),Size);
    for p in PrimeDivisors(n) do
      pa:=p^PValuation(n,p);
      nor:=IsNormal(G,SylowSubgroup(G,p));
      qnil:=Size(NormalClosure(G,Subgroup(G,Concatenation(List(Difference(PrimeDivisors(n),[p]),r->GeneratorsOfGroup(SylowSubgroup(G,r))))))) mod p <> 0;  # O^p(G) is a p'-group
      cntB:=Sum(Filtered(cl,c->c mod p=0));
      cntF:=Sum(Filtered(cl,c->c mod (n/pa)=0));
      AppendTo(out,n," ",i," ",p," ",pa," ",nor," ",qnil," ",cntB," ",cntF,"\n");
    od;
  od;
od; CloseStream(out); QUIT;
