exec(open('c3a1.py').read().split('# direct')[0])
from prod import nahm_AD
from fractions import Fraction as F
import nahm as N
C,D=N.CART['B3']; AD=[[F(C[i][j]*D[j])/2 for j in range(3)] for i in range(3)]
den,direct=nahm_AD(AD,D,[0,0,0],L//2); direct=direct[:L]
T1=mul(mul(mul(pinf(1,2,1),pinf(2,4,1)),mul(pinf(3,8,1),pinf(5,8,1))),inv(pinf(2,4)))
T2=2*mul(mono(1),mul(mul(mul(pinf(1,2,1),pinf(4,4,1)),mul(pinf(1,8,1),pinf(7,8,1))),inv(mul(pinf(4,8),pinf(4,8)))))
print('B3,A1 closed form matches to p^%d:'%(L-1), all(direct==T1+T2))
