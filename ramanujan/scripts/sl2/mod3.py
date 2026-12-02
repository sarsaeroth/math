# Tensor structure of the 12-dim S-matrix from mod2.py (numerical, S12.pkl).
import pickle, numpy as np
basis,S,Td=pickle.load(open('S12.pkl','rb')); S=np.array(S).real
idx={b:i for i,b in enumerate(basis)}
cof={1:4,2:1,3:3,4:2}; par={1:0,2:1,3:1,4:0}
F=[idx[('F',a,None)] for a in (1,2,3,4)]
H0=[idx[('H',cof[a],par[cof[a]])] for a in (1,2,3,4)]
H2=[idx[('H',cof[a],par[cof[a]]+2)] for a in (1,2,3,4)]
K=np.array([[2/3*np.sin(8*np.pi*a*b/9) for b in (1,2,3,4)] for a in (1,2,3,4)])
np.set_printoptions(precision=6,suppress=True,linewidth=150)
for nm,(I,J) in {'F->F':(F,F),'F->H0':(F,H0),'F->H2':(F,H2),'H0->F':(H0,F),'H0->H0':(H0,H0),'H0->H2':(H0,H2),'H2->F':(H2,F),'H2->H0':(H2,H0),'H2->H2':(H2,H2)}.items():
    blk=S[np.ix_(I,J)]
    with np.errstate(divide='ignore',invalid='ignore'):
        print(nm); print(np.where(np.abs(K)>1e-9,blk/K,blk))
print('T exponents*72: F',[round(Td[i]%1*72) for i in F],'H0',[round(Td[i]%1*72) for i in H0],'H2',[round(Td[i]%1*72) for i in H2])
