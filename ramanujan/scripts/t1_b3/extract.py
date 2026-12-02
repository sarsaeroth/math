import numpy as np, sys, pickle
exec(open('guess2.py').read().split("mode=sys.argv[1]")[0])
IQ={n:pinv(2,n) for n in range(22)}
A=[]
for k in range(KMAX):
    s=np.zeros(L,dtype=np.int64)
    for n1 in range(14):
        for n2 in range(22):
            e=2*n1*n1+2*n2*n2+k*k-2*n1*n2-2*n2*k
            if 0<=e<L: s[e:]=(s[e:]+mul(IQ[n1],IQ[n2])[:L-e])%P
    A.append(mul(s,pinv(1,k)))
pickle.dump(A,open('A.pkl','wb'))
r,J=3,4
for T in range(6,11):
    d=nullity(A,r,J,T); print('T',T,'nullity',d,flush=True)
    if d==1: break
# nullspace vector
unk=[(i,j,t) for i in range(r+1) for j in range(J+1) for t in range(T+1)]
rows=[]
for k in range(0,KMAX-r):
    for s in range(0,L-50):
        rows.append([A[k+i][s-t-j*k] if 0<=s-t-j*k<L else 0 for (i,j,t) in unk])
M=np.array(rows,dtype=np.int64)%P; n=M.shape[1]; rk=0; piv=[]
for c in range(n):
    nz=np.nonzero(M[rk:,c])[0]
    if len(nz)==0: continue
    pr=rk+nz[0]; M[[rk,pr]]=M[[pr,rk]]
    inv=pow(int(M[rk,c]),P-2,P); M[rk]=(M[rk]*inv)%P
    col=M[:,c].copy(); col[rk]=0; nzr=np.nonzero(col)[0]
    if len(nzr): M[nzr]=(M[nzr]-(col[nzr,None]*M[rk][None,:])%P)%P
    piv.append(c); rk+=1
    if rk==M.shape[0]: break
free=[c for c in range(n) if c not in piv][0]
v=[0]*n; v[free]=1
for idx,c in enumerate(piv): v[c]=(-int(M[idx,free]))%P
v=[x if x<P//2 else x-P for x in v]
g=0
from math import gcd
for x in v: g=gcd(g,abs(x))
v=[x//g for x in v]
import sympy as sp
q,K=sp.symbols('q K')   # K = q^k
for i in range(r+1):
    p=sum(v[unk.index((i,j,t))]*q**t*K**j for j in range(J+1) for t in range(T+1))
    print('p_%d ='%i, sp.factor(p))
