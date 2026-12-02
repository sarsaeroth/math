# Data for the full modular data (S,T) of D(G), G = SmallGroup(n,i).
# Writes sm_data/S_n_i.txt containing a GAP-readable record printed as python-ish lists:
#   blocks: for each class rep a: |C(a)|, |a|, list of characters of C(a) as value lists (as [re,im] floats? no: exact via E-exponents)
# We output the S matrix numerically: S[(a,rho),(b,sigma)] = 1/(|C(a)||C(b)|) sum_{g: [a, g b g^-1]=1} conj rho(g b g^-1) conj sigma(g^-1 a g)
# (normalisation 1/(|C(a)||C(b)|), Coste-Gannon-Ruelle) and T = rho(a)/rho(1).  Each entry printed as [re, im] with 12 digits.
SMatData:=function(n,i) local G,reps,Cs,Ts,cls,lab,S,T,a,b,ia,ib,g,h1,h2,p1,p2,r,s,row,val,out,cpos,f,idx,k,c;
  G:=SmallGroup(n,i);
  if IsSolvableGroup(G) and not IsPcGroup(G) then G:=Image(IsomorphismPcGroup(G)); fi;
  reps:=List(ConjugacyClasses(G),Representative);
  Cs:=List(reps,a->Centralizer(G,a)); Ts:=List(Cs,CharacterTable);
  cls:=List(Ts,ConjugacyClasses);
  cpos:=function(ia,y) return PositionProperty(cls[ia],c->y in c); end;
  lab:=[]; for ia in [1..Length(reps)] do for r in [1..Length(Irr(Ts[ia]))] do Add(lab,[ia,r]); od; od;
  k:=Length(lab);
  S:=List([1..k],x->List([1..k],y->0));
  for ia in [1..Length(reps)] do for ib in [1..Length(reps)] do
    a:=reps[ia]; b:=reps[ib];
    for g in G do
      h1:=b^(g^-1);   # g b g^-1
      if a*h1=h1*a then
        p1:=cpos(ia,h1); p2:=cpos(ib,a^g); # g^-1 a g
        for r in [1..Length(Irr(Ts[ia]))] do for s in [1..Length(Irr(Ts[ib]))] do
          idx:=[Position(lab,[ia,r]),Position(lab,[ib,s])];
          S[idx[1]][idx[2]]:=S[idx[1]][idx[2]]+GaloisCyc(Irr(Ts[ia])[r][p1],-1)*GaloisCyc(Irr(Ts[ib])[s][p2],-1);
        od; od;
      fi;
    od;
  od; od;
  for r in [1..k] do for s in [1..k] do S[r][s]:=S[r][s]/(Size(Cs[lab[r][1]])*Size(Cs[lab[s][1]])); od; od;
  T:=List(lab,l->Irr(Ts[l[1]])[l[2]][cpos(l[1],reps[l[1]])]/Irr(Ts[l[1]])[l[2]][1]);
  f:=function(z) local N,c; N:=Conductor(z); c:=CoeffsCyc(z,N);
    return [Sum([1..N],k->Float(c[k])*Cos(2*FLOAT.PI*(k-1)/N)),Sum([1..N],k->Float(c[k])*Sin(2*FLOAT.PI*(k-1)/N))]; end;
  out:=OutputTextFile(Concatenation("sm_data/S_",String(n),"_",String(i),".txt"),false); SetPrintFormattingStatus(out,false);
  AppendTo(out,List(lab,l->[Size(Cs[l[1]]),Order(reps[l[1]]),Irr(Ts[l[1]])[l[2]][1]]),"\n");
  AppendTo(out,List(T,f),"\n");
  for row in S do AppendTo(out,List(row,f),"\n"); od;
  CloseStream(out);
end;
