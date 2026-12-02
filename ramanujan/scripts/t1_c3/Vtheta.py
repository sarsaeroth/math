import numpy as np
L=300
def prodser(r):   # prod_d (y^d;y^d)^{e}
    z=np.zeros(L,dtype=object); z[0]=1
    for d,e in r.items():
        for n in range(d,L,d):
            for _ in range(abs(e)):
                if e>0: z=z-np.concatenate([np.zeros(n,dtype=object),z[:L-n]])
                else:
                    for k in range(n,L): z[k]+=z[k-n]
    return z
lhs=np.zeros(L,dtype=object)
for n in range(-30,31):
    e=n*(3*n-1)//2
    if 0<=e<L: lhs[e]+=(-1)**((n*(n-1)//2)%2)
rhs=prodser({2:3,1:-1,4:-1})
print('theta identity to y^%d:'%L, all(lhs==rhs))
