exec(open('c3a1.py').read().split('# direct')[0])
from prod import prod_exps, nahm_AD
from fractions import Fraction as F
import nahm as N
C,D=N.CART['B3']; AD=[[F(C[i][j]*D[j])/2 for j in range(3)] for i in range(3)]
den,direct=nahm_AD(AD,D,[0,0,0],L//2); direct=direct[:L]
SE=ser(); k=0
while 2*k*k<L:
    SE+=mul(mono(2*k*k),mul(mul(poch(2,4,k,1),poch(1,2,2*k,1)),inv(poch(4,4,2*k)))); k+=1
SO=ser(); k=0
while 2*k*k+2*k+1<L:
    SO+=mul(mono(2*k*k+2*k+1),2*mul(mul(poch(4,4,k,1),poch(1,2,2*k+1,1)),inv(poch(4,4,2*k+1)))); k+=1
E=mul(mul(pinf(2,4,1),pinf(1,2,1)),SE); O=mul(mul(pinf(4,4,1),pinf(1,2,1)),SO)
print('reduction ok',all(direct==E+O))
print('SE exps',prod_exps(SE,60))
s=SO[1:]; print('SO/2p exps',prod_exps([v//2 for v in s],60))
for name,S in [('E',E),('O',O)]:
  for r in (0,1):
    part=S[r::2]; k=next(i for i,v in enumerate(part) if v); part=part[k:]; lead=part[0]
    ok=all(int(v)%lead==0 for v in part)
    print(name,'parity',r,'lead',lead,'exps',prod_exps([v//lead for v in part],40) if ok else 'nondiv')
