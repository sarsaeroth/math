# p = q^{1/2}. Verify reduction of (C3,A1) Nahm sum to single sums, identify pieces.
import numpy as np
from prod import prod_exps
L=240
def ser(): z=np.zeros(L,dtype=object); return z
def one(): z=ser(); z[0]=1; return z
def mul(a,b): return np.convolve(a,b)[:L]
def mono(e,c=1):
    z=ser(); 
    if e<L: z[e]=c
    return z
def onepm(e,s):  # (1 + s p^e)
    z=one(); 
    if e<L: z[e]+=s
    return z
def inv(a):
    r=ser(); r[0]=1  # a[0]==1
    for n in range(1,L): r[n]=-sum(a[k]*r[n-k] for k in range(1,n+1))
    return r
def poch(a0,step,k,s=-1):  # prod_{j<k} (1 + s p^{a0+step j})
    z=one()
    for j in range(k): z=mul(z,onepm(a0+step*j,s))
    return z
def pinf(a0,step,s=-1):
    z=one(); e=a0
    while e<L: z=mul(z,onepm(e,s)); e+=step
    return z
# direct
from prod import nahm_AD
from fractions import Fraction as F
import nahm as N
C,D=N.CART['C3']; AD=[[F(C[i][j]*D[j])/2 for j in range(3)] for i in range(3)]
den,direct=nahm_AD(AD,D,[0,0,0],L//2)
direct=direct[:L]
E=ser(); k=0
while k*k<L:
    t=mul(mul(poch(1,2,k,1),poch(2,4,k,1)),inv(poch(2,2,2*k)))
    E+=mul(mono(k*k),t); k+=1
E=mul(mul(pinf(1,2,1),pinf(2,4,1)),E)
O=ser(); k=0
while k*k+k+1<L:
    t=mul(mul(poch(2,2,k,1),poch(4,4,k,1)),inv(poch(2,2,2*k+1)))
    O+=mul(mono(k*k+k+1),t); k+=1
O=4*mul(mul(pinf(2,2,1),pinf(4,4,1)),O)
print('reduction ok:', all(direct==E+O))
# claimed closed form
F0=mul(mul(inv(mul(mul(pinf(2,2),pinf(2,2)),pinf(2,2))), mul(mul(pinf(8,8),pinf(8,8)),mul(pinf(8,8),mul(pinf(8,8),mul(pinf(8,8),pinf(8,8)))))), inv(mul(pinf(16,16),mul(pinf(16,16),pinf(16,16)))))
F1=mul(mul(inv(mul(mul(pinf(2,2),pinf(2,2)),pinf(2,2))), mul(pinf(4,4),pinf(4,4))), pinf(16,16))
RHS=F0+6*mul(mono(1),F1)
print('closed form matches to p^%d:'%(L-1), all(direct==RHS))
np.save('c3a1_direct.npy',direct)
