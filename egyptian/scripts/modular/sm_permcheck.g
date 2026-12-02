# writes sm_data/P_n_i.txt : images lists of s and t on X (1-based)
Read("sm_sl2.g");
for g in GRPS do r:=SL2Data(g[1],g[2]);
  out:=OutputTextFile(Concatenation("sm_data/P_",String(g[1]),"_",String(g[2]),".txt"),false); SetPrintFormattingStatus(out,false);
  AppendTo(out,ListPerm(r.s,r.X),"\n",ListPerm(r.t,r.X),"\n"); CloseStream(out); od;
QUIT;
