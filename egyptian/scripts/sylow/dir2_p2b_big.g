# Orders A..B (> 1000) for which this SmallGroups install has data (mostly cube-free / few-prime orders).
# (1) bucket groups by class-size multiset, report buckets mixing Sylow-p normality;
# (2) for each p with v_p(n) >= 2: test M (N_p | n and N_p | N_{=p^j} for all j) vs normality;
#     for v_p(n) = 2 also Conjecture P2 (N_p | n, v_p(N_p) = 2, D1 integral).
# Usage: gap -q -c 'A:=1001; B:=2000;' dir2_p2b_big.g
out:=OutputTextFile(Concatenation("dir2_p2b_big_",String(A),"_",String(B),".txt"),false); SetPrintFormattingStatus(out,false);
ngr:=0; ncoll:=0; nmix:=0; fpM:=0; fpP2:=0; cases:=0;
for n in [A..B] do
  if IsPrimePowerInt(n) or not SmallGroupsAvailable(n) then continue; fi;
  ps:=PrimeDivisors(n);
  dict:=NewDictionary([1,2],true);
  for i in [1..NrSmallGroups(n)] do
    G:=SmallGroup(n,i); ngr:=ngr+1;
    if not IsPcGroup(G) and IsSolvableGroup(G) then G:=Image(IsomorphismPcGroup(G)); fi;
    cs:=SortedList(List(ConjugacyClasses(G),Size));
    nv:=List(ps,p->IsNormal(G,SylowSubgroup(G,p)));
    prev:=LookupDictionary(dict,cs);
    if prev=fail then AddDictionary(dict,cs,[[i,nv]]); else
      ncoll:=ncoll+1;
      for e in prev do if e[2]<>nv then nmix:=nmix+1;
        AppendTo(out,"MIXED ",n," ",e[1]," ",i," ",ps," ",e[2]," ",nv," ",Collected(cs),"\n"); fi; od;
      Add(prev,[i,nv]);
    fi;
    for k in [1..Length(ps)] do
      p:=ps[k]; a:=PValuation(n,p); if a<2 then continue; fi;
      cases:=cases+1;
      Nj:=List([0..a],j->Sum(Filtered(cs,c->PValuation(c,p)=j)));
      M:=Nj[1]<>0 and n mod Nj[1]=0 and ForAll(Nj,x->x mod Nj[1]=0);
      if M and not nv[k] then fpM:=fpM+1; AppendTo(out,"FP-M ",n," ",i," p=",p," N=",Nj,"\n"); fi;
      if (not M) and nv[k] then AppendTo(out,"FN-M?? ",n," ",i," p=",p,"\n"); fi;
      if a=2 then
        D1:=Sum(cs,c->p^(2-PValuation(c,p))*c)/n;
        P2:=n mod Nj[1]=0 and PValuation(Nj[1],p)=2 and IsInt(D1);
        if P2<>nv[k] then fpP2:=fpP2+1; AppendTo(out,"P2-FAIL ",n," ",i," p=",p," normal=",nv[k]," N=",Nj,"\n"); fi;
      fi;
    od;
  od;
od;
AppendTo(out,"done ",A,"..",B," groups ",ngr," collisions ",ncoll," mixed ",nmix," cases(v_p>=2) ",cases," FP-M ",fpM," P2-fail ",fpP2,"\n");
QUIT;
