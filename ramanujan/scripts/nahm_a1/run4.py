from prod import *
cases={}
for X in ['B3','C3']:
  C,D=N.CART[X]
  for Y in ['T1','A1']:
    y=N.YINV[Y]
    AD=[[F(C[i][j]*D[j])*y for j in range(3)] for i in range(3)]
    den,s=nahm_AD(AD,D,[0,0,0],70)
    print(X,Y,'den',den)
    if den==1: print(' exps',prod_exps(s,70))
    else:
      for r in range(den):
        part=s[r::den]; 
        # normalize leading
        k=next(i for i,v in enumerate(part) if v!=0); part=part[k:]
        lead=part[0]
        print(' part',r,'shift',k,'lead',lead, part[:12])
        if all(int(v)%lead==0 for v in part): print('  exps',prod_exps([v//lead for v in part],60))
