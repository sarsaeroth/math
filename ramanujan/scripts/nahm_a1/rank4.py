from prod import nahm_AD, prod_exps
from fractions import Fraction as F
def cartan(X,r):
    C=[[0]*r for _ in range(r)]
    for i in range(r): C[i][i]=2
    for i in range(r-1): C[i][i+1]=C[i+1][i]=-1
    if X=='B': C[r-2][r-1]=-2; D=[2]*(r-1)+[1]
    if X=='C': C[r-1][r-2]=-2; D=[1]*(r-1)+[2]
    return C,D
for X in 'CB':
    C,D=cartan(X,4)
    AD=[[F(C[i][j]*D[j],2) for j in range(4)] for i in range(4)]
    assert all(AD[i][j]==AD[j][i] for i in range(4) for j in range(4))
    den,s=nahm_AD(AD,D,[0]*4,22)
    for r in range(den):
        part=list(s[r::den]); k=next(i for i,v in enumerate(part) if v); part=part[k:]; lead=part[0]
        ok=all(int(v)%lead==0 for v in part)
        print(X+'4,A1 parity',r,'lead',lead,'exps',prod_exps([v//lead for v in part],20) if ok else 'nondiv')
