import pickle, numpy as np
L=300
f0=np.array(pickle.load(open('../t1_c3/t1_L300.pkl','rb'))['C3T1'][:L],dtype=object)
def mul(a,b): return np.convolve(a,b)[:L]
def prodser(r,N):   # prod over residues: r dict residue->exponent e meaning prod_{n≡res mod N}(1-q^n)^{e}
    z=np.zeros(L,dtype=object); z[0]=1
    for n in range(1,L):
        e=r.get(n%N,0)
        for _ in range(abs(e)):
            if e>0: z=z-np.concatenate([np.zeros(n,dtype=object),z[:L-n]])
            else:
                for k in range(n,L): z[k]+=z[k-n]
    return z
phi=np.zeros(L,dtype=object); Psi=np.zeros(L,dtype=object); T=np.zeros(L,dtype=object)
for m in range(-30,31):
    if 0<=m*m<L: phi[m*m]+=1
    if 0<=m*m+m<L: Psi[m*m+m]+=1
    e=(9*m*m+7*m)//2
    if 0<=e<L: T[e]+=(-1)**((m*(m+1)//2)%2)
# U0 = (-q;q^2)_inf (q^16,q^20,q^36;q^36)/(q^2;q^2)
U0=mul(prodser({r:-1 for r in range(1,36,2)},36), prodser({16:1,20:1,0:1},36))   # 1/(q;q^2) = (-q;q^2)? no: use (-q;q^2) = 1/(q;q^4)(q^3;q^4)... 
# (-q;q^2)_inf = prod_{n odd}(1+q^n) = prod_{n odd}(1-q^{2n})/(1-q^n): build directly instead
mq=np.zeros(L,dtype=object); mq[0]=1
for n in range(1,L,2): mq=mq+np.concatenate([np.zeros(n,dtype=object),mq[:L-n]])
mQ=np.zeros(L,dtype=object); mQ[0]=1
for n in range(2,L,2): mQ=mQ+np.concatenate([np.zeros(n,dtype=object),mQ[:L-n]])
invQ=prodser({r:-1 for r in range(0,2,2)},2)   # 1/(q^2;q^2): residues 0 mod 2
U0=mul(mul(mq,prodser({16:1,20:1,0:1},36)),invQ)
V0=np.concatenate([[0],mul(mul(mQ,T),invQ)[:L-1]])
qinf=prodser({0:1},1)
lhs=mul(qinf,f0)
rhs=mul(phi,U0)+mul(Psi,V0)
print('(q)_inf f0 == phi U0 + Psi V0 to q^%d:'%L, all(lhs==rhs))
