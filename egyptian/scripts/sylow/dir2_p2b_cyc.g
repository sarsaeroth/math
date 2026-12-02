# Cyclic Sylow theorem check: if P in Syl_p(G) is cyclic, then P normal <=> N_p divides |G|.
# Also |P| = 4 criterion: P normal <=> N_2 = |G| or (3 N_2 = |G| and N_{=2} = 0).
# Usage: gap -q -c 'A:=2; B:=500;' dir2_p2b_cyc.g   (skips orders with > 2000 groups)
out:=OutputTextFile(Concatenation("dir2_p2b_cyc_",String(A),"_",String(B),".txt"),false); SetPrintFormattingStatus(out,false);
nc:=0; nbad:=0; n4:=0; bad4:=0; skipped:=[];
for n in [A..B] do
  if IsPrimePowerInt(n) or not SmallGroupsAvailable(n) then continue; fi;
  if NrSmallGroups(n)>2000 then Add(skipped,n); continue; fi;
  ps:=Filtered(PrimeDivisors(n),p->PValuation(n,p)>=2);
  if ps=[] then continue; fi;
  for i in [1..NrSmallGroups(n)] do
    G:=SmallGroup(n,i); cs:=List(ConjugacyClasses(G),Size);
    for p in ps do
      S:=SylowSubgroup(G,p); nor:=IsNormal(G,S); Np:=Sum(Filtered(cs,c->c mod p<>0));
      if IsCyclic(S) then nc:=nc+1;
        if nor <> (n mod Np = 0) then nbad:=nbad+1; AppendTo(out,"CYC-FAIL ",n," ",i," p=",p,"\n"); fi;
      fi;
      if p=2 and PValuation(n,2)=2 then n4:=n4+1;
        N1:=Sum(Filtered(cs,c->PValuation(c,2)=1));
        if nor <> (Np=n or (3*Np=n and N1=0)) then bad4:=bad4+1; AppendTo(out,"P4-FAIL ",n," ",i,"\n"); fi;
      fi;
    od;
  od;
od;
AppendTo(out,"done ",A,"..",B," cyclic cases ",nc," failures ",nbad,"; |P|=4 cases ",n4," failures ",bad4," skipped orders ",skipped,"\n");
QUIT;
