import numpy as np, sys
P=2147483629
L=170; KMAX=30
def pinv(d,n):
    z=np.zeros(L,dtype=np.int64); z[0]=1
    for j in range(1,n+1):
        s=d*j
        for k in range(s,L): z[k]=(z[k]+z[k-s])%P
    return z
def mul(a,b):
    return np.array([int(v)%P for v in np.convolve(a.astype(object),b.astype(object))[:L]],dtype=np.int64)
def nullity(A,r,J,T,K0=0):
    unk=[(i,j,t) for i in range(r+1) for j in range(J+1) for t in range(T+1)]
    rows=[]
    for k in range(K0,KMAX-r):
        for s in range(0,L-50):
            rows.append([A[k+i][s-t-j*k] if 0<=s-t-j*k<L else 0 for (i,j,t) in unk])
    M=np.array(rows,dtype=np.int64)%P; n=M.shape[1]; rk=0
    for c in range(n):
        nz=np.nonzero(M[rk:,c])[0]
        if len(nz)==0: continue
        pr=rk+nz[0]; M[[rk,pr]]=M[[pr,rk]]
        inv=pow(int(M[rk,c]),P-2,P); M[rk]=(M[rk]*inv)%P
        col=M[:,c].copy(); col[rk]=0
        nzr=np.nonzero(col)[0]
        if len(nzr): M[nzr]=(M[nzr]-(col[nzr,None]*M[rk][None,:])%P)%P
        rk+=1
        if rk==M.shape[0]: break
    return n-rk
mode=sys.argv[1]
if mode=='test':
    A=[]
    for k in range(KMAX):
        z=np.zeros(L,dtype=np.int64)
        if k*k<L: z[k*k:]=pinv(1,k)[:L-k*k]
        A.append(z)
    for (r,J,T) in [(1,1,1),(1,2,1),(1,2,2)]: print('test RR',r,J,T,'nullity',nullity(A,r,J,T))
else:
    IQ={n:pinv(2,n) for n in range(22)}
    A=[]
    for k in range(KMAX):
        s=np.zeros(L,dtype=np.int64)
        for n1 in range(14):
            for n2 in range(22):
                e=2*n1*n1+2*n2*n2+k*k-2*n1*n2-2*n2*k
                if 0<=e<L: s[e:]=(s[e:]+mul(IQ[n1],IQ[n2])[:L-e])%P
        A.append(mul(s,pinv(1,k)))
    for r in (3,4,5):
        for J in (3,4,5):
            for T in (6,10):
                d=nullity(A,r,J,T); print('order',r,'J',J,'T',T,'nullity',d,flush=True)
                if d>0: sys.exit()
