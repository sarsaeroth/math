for i in [326,469] do G:=SmallGroup(256,i);
 cl:=ConjugacyClasses(G);
 Print(i," CE ",Collected(List(cl,Size))," r=",Sum(cl,c->NrConjugacyClasses(Centralizer(G,Representative(c)))),"\n"); od;
QUIT;
