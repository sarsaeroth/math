# Non-p-nilpotent family G = A x| (P x| W), P = C_p^2, W a p'-subgroup of GL(2,p), A = sum of irreducible M-modules.
# Records p-adic profile and the P2 / test-M conditions for non-normal P.
# usage: set p, BOUND, QS, MAXK before reading.
GL2:=GL(2,p);
Ws:=Filtered(List(ConjugacyClassesSubgroups(GL2),Representative),W->Size(W) mod p<>0 and Size(W)>1);
out:=OutputTextFile(Concatenation("dir2_char_fam_",String(p),".txt"),false); SetPrintFormattingStatus(out,false);
prof:=function(G)
  local cs,n,N,c,j;
  n:=Size(G); N:=[0,0,0];
  for c in ConjugacyClasses(G) do j:=PValuation(Size(c),p); if j<=2 then N[j+1]:=N[j+1]+Size(c); else return fail; fi; od;
  return N;
end;
for wi in [1..Length(Ws)] do
  W:=Ws[wi];
  M:=SemidirectProduct(W,GF(p)^2); iso:=IsomorphismPcGroup(M); Mp:=Image(iso);
  Pm:=SylowSubgroup(Mp,p);
  cand:=[];  # list of [q, rho, dim, nontrivialOnP]
  for q in QS do
    mods:=IrreducibleModules(Mp,GF(q),0);
    for m in mods[2] do
      if q^m.dimension*Size(Mp)>BOUND then continue; fi;
      rho:=GroupHomomorphismByImages(Mp,GL(m.dimension,q),mods[1],m.generators);
      Add(cand,[q,rho,m.dimension,not IsSubset(Kernel(rho),Pm)]);
    od;
  od;
  Print("W ",wi," |W|=",Size(W)," cands ",Length(cand),"\n");
  for k in [1..MAXK] do
    for combo in UnorderedTuples([1..Length(cand)],k) do
      if not ForAny(combo,i->cand[i][4]) then continue; fi;
      sz:=Product(combo,i->cand[i][1]^cand[i][3])*Size(Mp);
      if sz>BOUND then continue; fi;
      G:=Mp; epi:=IdentityMapping(Mp);
      for i in combo do
        rho:=cand[i][2]; pc:=Pcgs(G);
        mats:=List(pc,g->Image(rho,Image(epi,g)));
        mo:=GModuleByMats(mats,GF(cand[i][1]));
        G2:=SplitExtension(G,mo); pc2:=Pcgs(G2);
        pr:=GroupHomomorphismByImages(G2,G,pc2{[1..Length(pc)]} ,List(pc,x->x)); # may fail
        if pr=fail then
          pr:=GroupHomomorphismByImages(G2,G,pc2,Concatenation(List(pc,x->x),List([Length(pc)+1..Length(pc2)],x->One(G))));
        fi;
        if pr=fail then Error("proj"); fi;
        epi:=pr*epi; G:=G2;
      od;
      P:=SylowSubgroup(G,p);
      if IsNormal(G,P) then continue; fi;
      N:=prof(G); n:=Size(G);
      t:=Size(Normalizer(G,P))/Size(Centralizer(G,P));
      base:= n mod N[1]=0 and PValuation(N[1],p)=2;
      tm:= base and N[2] mod N[1]=0 and N[3] mod N[1]=0;
      D1:=(p^2*N[1]+p*N[2]+N[3])/n;
      zp:=PValuation(Size(Centre(G)),p);
      if base then
        AppendTo(out,"W",wi," |W|=",Size(W)," combo=",List(combo,i->[cand[i][1],cand[i][3],cand[i][4]]),
          " |G|=",n," N=",N," t=",t," s=",n/N[1]," M=",tm," D1=",D1," zp=",zp,"\n");
      fi;
      cnt:=cnt+1; if cnt mod 50=0 then Print(cnt," ",n,"\n"); fi;
    od;
  od;
  AppendTo(out,"W",wi," done, nonnormal so far ",cnt,"\n");
od;
AppendTo(out,"DONE\n"); CloseStream(out);
