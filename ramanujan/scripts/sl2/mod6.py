# Tensor form of the V_B S-matrix (numerical S12B.pkl): search signs and Galois index m.
import pickle, numpy as np, itertools
basis,S,Td=pickle.load(open('S12B.pkl','rb')); S=S.real
idx={b:i for i,b in enumerate(basis)}
acof={1:4,2:1,3:3,4:2}     # c -> a
ex=lambda b: round(Td[idx[b]]%1*36)
E=[idx[('E',c,None)] for c in (1,2,3,4)]
# F piece with T3-eigenvalue 1 (exponent = E-exponent+1/4) and -1
F1=[]; F2=[]; ks=[]
for c in (1,2,3,4):
    a=acof[c]; k=[k for k in (0,1) if (ex(('F',a,k))-ex(('E',c,None))-9)%36==0][0]
    ks.append(k); F1.append(idx[('F',a,k)]); F2.append(idx[('F',a,1-k)])
print('c -> (a,k) for T3=1 piece:',[(acof[c],k) for c,k in zip((1,2,3,4),ks)])
r2=2**.5
S3=np.array([[0,1/r2,1/r2],[1/r2,.5,-.5],[1/r2,-.5,.5]])
order=E+F1+F2
Sp=S[np.ix_(order,order)]
best=None
for m in (1,2,4,5,7,8):
    K=np.array([[2/3*np.sin(2*np.pi*m*a*b/9) for b in (1,2,3,4)] for a in (1,2,3,4)])
    for eE in itertools.product((1,-1),repeat=4):
        for eF in itertools.product((1,-1),repeat=4):
            d=np.array(list(eE)+[x*r2 for x in eF]+[x*r2 for x in eF])
            # new basis w = d*v ; S_new = D S D^{-1}
            Sn=(d[:,None]*Sp)/d[None,:]
            err=abs(Sn-np.kron(S3,K)).max()
            if best is None or err<best[0]: best=(err,m,eE,eF)
print('best: err %.2e, m=%d, signs E %s, signs F %s'%best)
print('T exponents/36: E',[ex(basis[i]) for i in E],'F1',[ex(basis[i]) for i in F1],'F2',[ex(basis[i]) for i in F2])
