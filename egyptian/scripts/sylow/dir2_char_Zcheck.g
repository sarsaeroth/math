# Proposition Z / Theorem Z checks for |G|_p = p^2, orders 501..1000.
out:=OutputTextFile("dir2_char_Zcheck.txt",false); SetPrintFormattingStatus(out,false);
ci:=0; cii:=0; fi_:=0; fii:=0;
for n in [501..1000] do
  ps:=Filtered(PrimeDivisors(n),p->PValuation(n,p)=2);
  if ps=[] or IsPrimePowerInt(n) or NrSmallGroups(n)>3000 then continue; fi;
  for i in [1..NrSmallGroups(n)] do
    G:=SmallGroup(n,i); cs:=List(ConjugacyClasses(G),Size); z:=Number(cs,x->x=1);
    for p in ps do
      nor:=IsNormal(G,SylowSubgroup(G,p));
      Np:=Sum(Filtered(cs,x->x mod p<>0)); N2:=Sum(Filtered(cs,x->x mod p^2=0));
      if z mod p=0 then ci:=ci+1; if nor<>(n mod Np=0) then fi_:=fi_+1; AppendTo(out,"i FAIL ",n," ",i," ",p,"\n"); fi; fi;
      if nor and N2=0 then cii:=cii+1; if z mod p<>0 then fii:=fii+1; AppendTo(out,"ii FAIL ",n," ",i," ",p,"\n"); fi; fi;
    od;
  od;
od;
AppendTo(out,"cases (i) ",ci," fails ",fi_,"; cases (ii) ",cii," fails ",fii,"\n"); CloseStream(out); QUIT;
