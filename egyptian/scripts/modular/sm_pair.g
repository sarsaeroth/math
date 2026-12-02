# dump class sizes and character degrees for all groups of order <= 128
out := OutputTextFile("sm_data/pair_1_128.txt", false);
SetPrintFormattingStatus(out, false);
for n in [1..128] do
  for i in [1..NrSmallGroups(n)] do
    G := SmallGroup(n,i);
    cs := SortedList(List(ConjugacyClasses(G), Size));
    dg := SortedList(CharacterDegrees(G), function(a,b) return a[1]<b[1]; end);
    dl := Concatenation(List(dg, p -> ListWithIdenticalEntries(p[2], p[1])));
    PrintTo(out, n, " ", i, " ", cs, " ", dl, "\n");
  od;
od;
CloseStream(out);
QUIT;
