# dump class equations (sorted centralizer orders) of SmallGroups of order <= 24
SizeScreen([4000,100]);
PrintTo("vf_classeq_24.txt","");
for n in [1..24] do for i in [1..NumberSmallGroups(n)] do
  G:=SmallGroup(n,i);
  s:=String([[n,i], SortedList(List(ConjugacyClasses(G), c->n/Size(c))), StructureDescription(G)]);
  RemoveCharacters(s," "); AppendTo("vf_classeq_24.txt", s, "\n");
od; od;
