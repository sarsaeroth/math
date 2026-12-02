# Explicit p-nilpotent groups G = A x| P, P = C_p^2 = <a,b>, A abelian, built as a subgroup of a direct product
# of groups X_i = W_i x| <c_i> (|c_i| = p), with a -> c_i^{e_i}, b -> c_i^{f_i}; the kernel line of P on W_i is
# determined by (e_i, f_i).  Used to check the closed formulas of dir2_p2b_wsearch.py on real groups.
Fibre:=function(p,list)   # list of [X, e, f]; X has normal p-complement W and Sylow p of order p
  local D,gens,a,b,k,X,emb,c,W;
  D:=DirectProduct(List(list,x->x[1])); gens:=[]; a:=One(D); b:=One(D);
  for k in [1..Length(list)] do
    X:=list[k][1]; emb:=Embedding(D,k);
    c:=First(GeneratorsOfGroup(SylowSubgroup(X,p)),g->Order(g)=p);
    W:=HallSubgroup(X,Difference(PrimeDivisors(Size(X)),[p]));
    Append(gens,List(GeneratorsOfGroup(W),g->Image(emb,g)));
    a:=a*Image(emb,c^list[k][2]); b:=b*Image(emb,c^list[k][3]);
  od;
  return Group(Concatenation(gens,[a,b]));
end;
Report:=function(G,p)
  local cs,n,Nj;
  cs:=List(ConjugacyClasses(G),Size); n:=Size(G);
  Nj:=List([0..2],j->Sum(Filtered(cs,c->PValuation(c,p)=j)));
  Print("|G|=",n," normal=",IsNormal(G,SylowSubgroup(G,p))," N=",Nj," |G|/N_p=",n/Nj[1],
        " N_=p/N_p=",Nj[2]/Nj[1]," D1=",(p^2*Nj[1]+p*Nj[2]+Nj[3])/n,"\n");
end;
# p = 2: D10 x D18 (w = (5,9,1)): expect |G|/N_2 = 3
Report(Fibre(2,[[DihedralGroup(10),1,0],[DihedralGroup(18),0,1]]),2);
# p = 3: w = (1, 13, 25, 124): kernels <b>, <ab>, <ab^2>, <ab^2>; expect |G|/N_3 = 4 (passes base, fails D1 and M)
X13:=SmallGroup(39,1); X25:=First(AllSmallGroups(75),g->not IsAbelian(g) and IsElementaryAbelian(SylowSubgroup(g,5)));
X4:=AlternatingGroup(4); X31:=SmallGroup(93,1);
G:=Fibre(3,[[X13,1,0],[X25,1,2],[X4,1,1],[X31,1,1]]);
G:=Image(IsomorphismPcGroup(G)); Report(G,3);
QUIT;
