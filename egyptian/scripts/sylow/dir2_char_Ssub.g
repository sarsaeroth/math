# Is S = {x : p does not divide |x^G|} a subgroup?  Compare with normality of Sylow p.
out:=OutputTextFile("dir2_char_Ssub.txt",false); SetPrintFormattingStatus(out,false);
for n in [2..400] do
  if IsPrimePowerInt(n) or n in [256,384] then continue; fi;
  ps:=PrimeDivisors(n);
  for i in [1..NrSmallGroups(n)] do
    G:=SmallGroup(n,i); cc:=ConjugacyClasses(G);
    for p in ps do
      P:=SylowSubgroup(G,p); nor:=IsNormal(G,P);
      Scl:=Filtered(cc,c->Size(c) mod p<>0);
      Ssz:=Sum(Scl,Size);
      if n mod Ssz<>0 then sub:=false;
      else
        H:=Subgroup(G,Concatenation(List(Scl,c->[Representative(c)])));
        H:=NormalClosure(G,H);
        sub:=(Size(H)=Ssz);
      fi;
      if sub and not nor then
        C:=Centralizer(G,P);
        AppendTo(out,n," ",i," ",p," Ssize=",Ssz," C=",Size(C)," S=C:",Size(C)=Ssz,
          " P=",IdGroup(P)," ZP=",Size(Centre(P))," G/S normalSylow:",
          IsNormal(G,ClosureGroup(H,P)),"\n");
      fi;
      if sub=false and nor then AppendTo(out,"ERROR ",n," ",i," ",p,"\n"); fi;
    od;
  od;
od;
AppendTo(out,"DONE\n"); CloseStream(out); QUIT;
