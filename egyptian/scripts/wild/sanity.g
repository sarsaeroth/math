for G in [AbelianGroup([4,4,2]),AbelianGroup([2,2,2]),AbelianGroup([4,4,4]),AbelianGroup([2,2,2,2]),AbelianGroup([8,8,2]),AbelianGroup([4,2,2]),QuaternionGroup(8),DihedralGroup(8)] do
  id:=IdGroup(G); Print(StructureDescription(G)," ",id," ");
  for l in SplitString(StringFile("q2_profiles.txt"),"\n") do
    w:=SplitString(l," ");
    if Length(w)>3 and Int(w[1])=Log(id[1],2) and Int(w[2])=id[2] then Print(w[4]); fi;
  od; Print("\n");
od; QUIT;
