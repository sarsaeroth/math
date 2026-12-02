# Run SL2Data on all groups of order lo..hi; also test the orbit formula
#   triv = #(classes of cyclic subgroups) + sum_{noncyclic abelian A=<a,b>, up to conj} [(Z/n)^x : det(N_G(A) on Lambda^2 A)]
Read("sm_sl2.g");
OrbitFormula:=function(G) local cnt,A,ab,m,n,a,b,N,dets,g,ai,bi,co,i,j,k,l,elA,units;
  cnt:=0;
  for A in List(ConjugacyClassesSubgroups(G),Representative) do
    if not IsAbelian(A) then continue; fi;
    if IsCyclic(A) then cnt:=cnt+1; continue; fi;
    if Length(MinimalGeneratingSet(A))>2 then continue; fi;   # not 2-generated
    # invariant factors m>=n, n|m
    n:=Size(A)/Exponent(A); m:=Exponent(A);
    a:=First(AsList(A),x->Order(x)=m);
    b:=First(AsList(A),y->Order(y)=n and Size(Group(a,y))=Size(A) and Size(Intersection(Group(a),Group(y)))=1);
    co:=NewDictionary(One(A),true);
    for i in [0..m-1] do for j in [0..n-1] do AddDictionary(co,a^i*b^j,[i,j]); od; od;
    N:=Normalizer(G,A); dets:=[];
    for g in GeneratorsOfGroup(N) do
      ai:=LookupDictionary(co,a^g); bi:=LookupDictionary(co,b^g);
      Add(dets,(ai[1]*bi[2]-ai[2]*bi[1]) mod n);
    od;
    units:=Filtered([1..n],x->Gcd(x,n)=1);
    cnt:=cnt+Length(units)/Size(Group(List(dets,d->ZmodnZObj(d,n)),ZmodnZObj(1,n)));
  od;
  return cnt;
end;
out:=OutputTextFile(Concatenation("sm_data/sl2_",tag,".txt"),false); SetPrintFormattingStatus(out,false);
for n in [lo..hi] do for i in [1..NrSmallGroups(n)] do
  r:=SL2Data(n,i);
  AppendTo(out,n," ",i," X=",r.X," N=",r.N," |P|=",r.P," triv=",r.orbits," formula=",OrbitFormula(SmallGroup(n,i))," comm=",r.comm,
     " dec=",List(r.dec,d->[d[1],d[2]]),"\n");
od; od;
CloseStream(out); QUIT;
