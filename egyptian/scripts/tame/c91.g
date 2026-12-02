F:=FreeGroup("s","t");s:=F.1;t:=F.2;
G1:=Image(IsomorphismPcGroup(F/[t^91,s^3,s*t*s^-1*t^-191]));;
G2:=Image(IsomorphismPcGroup(F/[t^91,s^3,s*t*s^-1*t^-107]));;
ce:=G->SortedList(List(ConjugacyClasses(G),x->Size(Centralizer(G,Representative(x)))));
Print(IdGroup(G1)," ",IdGroup(G2)," same class eq: ",ce(G1)=ce(G2)," ",Collected(ce(G1)),"\n");QUIT;
