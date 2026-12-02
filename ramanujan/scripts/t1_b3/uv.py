# U,V for (B3,T1) b=0 via symmetric form:
# (Q)_inf f = sum_{m in Z,k,j>=0} q^{m^2+(m+k)^2+j^2} (-q;q)_{k+j}/((Q)_k (Q)_j)
# U = sum_{k even,j} q^{k^2/2+j^2}(-q;q)_{k+j}/((Q)_k(Q)_j),  V = sum_{k odd,j} q^{(k^2+1)/2+j^2}(...)
from base import *
import pickle
L=300
def series(L=L):
    invQ=[[1]+[0]*(L-1)]   # 1/(Q;Q)_k
    k=0
    while 2*(k+1)<L*2 and k<40:
        k+=1; s=invQ[-1][:]
        for i in range(2*k,L): s[i]+=s[i-2*k]
        invQ.append(s)
    mq=[[1]+[0]*(L-1)]     # (-q;q)_n
    for n in range(1,80):
        s=mq[-1][:]
        for i in range(L-1,n-1,-1): s[i]+=s[i-n]
        mq.append(s)
    U=[0]*L; V=[0]*L
    for k in range(0,40):
        e0=(k*k)//2 if k%2==0 else (k*k+1)//2
        if e0>=L: break
        for j in range(0,40):
            e=e0+j*j
            if e>=L: break
            t=mul(mul(invQ[k],invQ[j],L-e),mq[k+j],L-e)
            tgt=U if k%2==0 else V
            for i,x in enumerate(t): tgt[e+i]+=x
    return U,V
if __name__=='__main__':
    U,V=series()
    pickle.dump((U,V),open('uv300.pkl','wb'))
    phi=[0]*L; psi=[0]*L
    for m in range(-20,21):
        if 2*m*m<L: phi[2*m*m]+=1
        if 2*(m*m+m)<L: psi[2*(m*m+m)]+=1
    rhs=[a+b for a,b in zip(mul(phi,U),mul(psi,V))]
    f=get(); lhs=mul(eta(2,1,L),f)
    print('check (Q)f = phi U + psi V to q^%d:'%(L-1), lhs==rhs)
    print(U[:30]); print(V[:30])
