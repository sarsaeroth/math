import pickle, numpy as np
Lq=300; Lp=2*Lq
f0=pickle.load(open('../t1_c3/t1_L300.pkl','rb'))['B3T1'][:Lq]
def ser_prod(factors,L):
    # factors: list of (start, step, sign, power): prod_{i>=0} (1 + sign p^{start+step i})^{power}
    z=np.zeros(L,dtype=object); z[0]=1
    for start,step,sign,power in factors:
        e=start
        while e<L:
            for _ in range(abs(power)):
                if power>0:
                    z=z+sign*np.concatenate([np.zeros(e,dtype=object),z[:L-e]])
                else:
                    # divide by (1+sign p^e)
                    for k in range(e,L): z[k]-=sign*z[k-e]
            e+=step
    return z
# F(p) = (-p;p^2)^3 (p^4,p^5,p^9;p^9) / (p^4;p^4)
F=ser_prod([(1,2,+1,3),(4,9,-1,1),(5,9,-1,1),(9,9,-1,1),(4,4,-1,-1)],Lp)
even=[F[2*n] for n in range(Lq)]   # (F(p)+F(-p))/2 at p=q^{1/2}
print('f0 == even part of F, to q^%d:'%(Lq-1), list(even)==list(f0))
