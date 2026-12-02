# V_B: closure of the (B3,T1) functions.  Basis: E_c(tau) = p^{-lam_c} * (parity piece of g_c), p=q^{1/2}  (c=1..4; c=4,1,2 are Nahm sums),
# and the 2-dissection pieces (in q^{1/2}) of the C3 functions F_a(tau/2).
from modlib import *
import random, mpmath, pickle
from mpmath import nstr, sin
random.seed(5)
par={1:0,2:1,3:1,4:0}
def Fpiece(a,k,t):   # part of F_a(tau/2)=q^{C/2} sum f_n q^{n/2} with n = k mod 2
    C=C3[a]['C']; ph=e(-mpf(C.numerator)/C.denominator/2)
    return (FC(a,t/2)+(-1)**k*ph*FC(a,(t+1)/2))/2
basis=[('E',c,None) for c in (1,2,3,4)]+[('F',a,k) for k in (0,1) for a in (1,2,3,4)]
def ev(bv,t):
    if bv[0]=='E': return piece(bv[1],par[bv[1]],t/2)
    return Fpiece(bv[1],bv[2],t)
taus=[mpc(random.uniform(-0.45,0.45),random.uniform(0.85,1.3)) for _ in range(16)]
A=matrix(16,12); B=matrix(16,12); Tm=matrix(16,12)
for i,t in enumerate(taus):
    for j,bv in enumerate(basis):
        A[i,j]=ev(bv,t); B[i,j]=ev(bv,-1/t); Tm[i,j]=ev(bv,t+1)
S=matrix(12,12); res=0
for j in range(12):
    x=mpmath.qr_solve(A,B[:,j])[0]; res=max(res,mpmath.norm(A*x-B[:,j]))
    for k in range(12): S[j,k]=x[k]
print('V_B: max residual of S fit (16 points, 12 unknowns):',nstr(res,3))
Td=[]
for j in range(12):
    r=[Tm[i,j]/A[i,j] for i in range(16)]
    assert max(abs(w-r[0]) for w in r)<1e-25
    Td.append(mpmath.arg(r[0])/(2*pi))
print('T exponents*36:',[nstr(w%1*36,8) for w in Td])
import numpy as np
np.set_printoptions(precision=5,suppress=True,linewidth=200)
Sn=np.array([[complex(S[j,k]) for k in range(12)] for j in range(12)])
print('max |Im S|',abs(Sn.imag).max()); print(Sn.real)
pickle.dump((basis,Sn,[float(w) for w in Td]),open('S12B.pkl','wb'))
