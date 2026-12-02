for pair in [[CyclicGroup(IsPermGroup,2),2],[CyclicGroup(IsPermGroup,2),3],[CyclicGroup(IsPermGroup,3),2],[CyclicGroup(IsPermGroup,3),3],[SymmetricGroup(3),2],[SymmetricGroup(3),3]] do
  W := WreathProduct(pair[1], SymmetricGroup(pair[2]));
  Print(Size(pair[1]), " ", pair[2], " ", SortedList(List(ConjugacyClasses(W), c->Size(Centralizer(W,Representative(c))))), "\n");
od;
QUIT;
