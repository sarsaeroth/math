# Full 12-dim space V_C: basis F_a (a=1..4), H_{c,j}(tau)=piece4(c,j,tau/4), (c,j) with j=0,2 for c=1,4 and j=1,3 for c=2,3.
# Compute S numerically (v(-1/tau) = S v(tau)) and compare with (tensor) closed form; check T diagonal.
from modlib import *
import random, mpmath, pickle
from mpmath import sin, nstr
random.seed(7)
par={1:0,2:1,3:1,4:0}
basis=[('F',a,None) for a in (1,2,3,4)]+[('H',c,par[c]+2*k) for k in (0,1) for c in (1,2,3,4)]
def ev(bv,t):
    if bv[0]=='F': return FC(bv[1],t)
    return piece4(bv[1],bv[2],t/4)
taus=[mpc(random.uniform(-0.45,0.45),random.uniform(0.85,1.3)) for _ in range(16)]
A=matrix(len(taus),12); B=matrix(len(taus),12); Tm=matrix(len(taus),12)
for i,t in enumerate(taus):
    for j,bv in enumerate(basis):
        A[i,j]=ev(bv,t); B[i,j]=ev(bv,-1/t); Tm[i,j]=ev(bv,t+1)
# solve B[i,:] = sum_k S[j,k] A[i,k]  (least squares, 16 points for 12 unknowns)
S=matrix(12,12); res=0
for j in range(12):
    x=mpmath.qr_solve(A,B[:,j])[0]
    res=max(res,mpmath.norm(A*x-B[:,j]))
    for k in range(12): S[j,k]=x[k]
print('max residual of S fit:',nstr(res,3))
# T
Td=[]
for j,bv in enumerate(basis):
    r=[Tm[i,j]/A[i,j] for i in range(len(taus))]
    assert max(abs(v-r[0]) for v in r)<1e-25
    Td.append(mpmath.arg(r[0])/(2*pi))
print('T exponents (mod 1):',[str(mpmath.identify(v%1)) if False else nstr(v%1*72,12) for v in Td],' (units of 1/72)')
s=lambda a,c: mpf(2)/3*sin(2*pi*a*c/9)
print('S matrix entries divided by (2/3) sin(2 pi a c/9), rows/cols =',[b for b in basis])
for j in range(12):
    row=[]
    for k in range(12):
        d=s(basis[j][1],basis[k][1])
        if abs(d)<1e-30: row.append('0/0' if abs(S[j,k])<1e-25 else 'X'+nstr(S[j,k],8)); continue
        v=S[j,k]/d
        row.append(nstr(mpmath.chop(v,1e-25),8))
    print(basis[j],row)
print('S^2 = 1 ?',nstr(mpmath.norm(S*S-mpmath.eye(12)),3))
pickle.dump((basis,[[complex(S[j,k]) for k in range(12)] for j in range(12)],[float(v) for v in Td]),open('S12.pkl','wb'))
