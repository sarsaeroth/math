# Claim R: if Esub = C_p^2 acts faithfully and coprimely on K, some conjugacy class of K has trivial stabilizer in Esub.
# (Proved for nilpotent K in dir2_sylow_normality.md; here: non-nilpotent K of order <= NMAX, p odd.)
# Usage: gap -q -c 'p:=3; NMAX:=500;' dir2_p2b_claimR.g
out:=OutputTextFile(Concatenation("dir2_p2b_claimR_",String(p),".txt"),false); SetPrintFormattingStatus(out,false);
checked:=0; bad:=0;
for n in [2..NMAX] do
  if n mod p = 0 or IsPrimePowerInt(n) or NrSmallGroups(n) > 1000 then continue; fi;   # skip huge orders (e.g. 384, 576)
  for i in [1..NrSmallGroups(n)] do
    K:=SmallGroup(n,i);
    if IsNilpotent(K) then continue; fi;
    A:=AutomorphismGroup(K);
    if Size(A) mod p^2 <> 0 then continue; fi;
    S:=SylowSubgroup(A,p);
    Es:=Filtered(List(ConjugacyClassesSubgroups(S),Representative),Esub->Size(Esub)=p^2 and IsElementaryAbelian(Esub));
    cl:=ConjugacyClasses(K);
    for Esub in Es do
      nont:=Filtered(AsList(Esub),y->not IsOne(y));
      reg:=First(cl,c->ForAll(nont,y->not (Image(y,Representative(c)) in c)));
      checked:=checked+1;
      if reg=fail then bad:=bad+1; AppendTo(out,"NO REGULAR CLASS ",n," ",i," ",StructureDescription(K),"\n"); fi;
    od;
    if Length(Es)>0 then AppendTo(out,n," ",i," Esub-classes ",Length(Es),"\n"); fi;
  od;
od;
AppendTo(out,"done p=",p," NMAX=",NMAX," actions checked ",checked," failures ",bad,"\n");
QUIT;
