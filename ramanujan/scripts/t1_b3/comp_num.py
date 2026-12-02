# numeric check: W_{a,2} == (w;x)_inf sum_j x^{j^2+j} B_j(w)  and == (-p;p) Theta/(p^4;p^4)
import numpy as np
L=120
def mulp(z,e,s):
    return z+s*np.concatenate([np.zeros(e,dtype=object),z[:L-e]]) if e<L else z
def divp(z,e,s):  # divide by (1+s p^e)
    z=z.copy()
    for k in range(e,L): z[k]-=s*z[k-e]
    return z
def prod_list(fs):  # list of (e, s, pow)
    z=np.zeros(L,dtype=object); z[0]=1
    for e,s,pw in fs:
        for _ in range(abs(pw)): z=mulp(z,e,s) if pw>0 else divp(z,e,s)
    return z
def W(a,b):
    out=np.zeros(L,dtype=object)
    for k in range(12):
        for j in range(9):
            e=k*k+2*j*j+a*k+b*j
            if e>=L: continue
            fs=[(2*i,1,1) for i in range(1,k+j+1)]+[(4*i,-1,-1) for i in range(1,k+1)]+[(4*i,-1,-1) for i in range(1,j+1)]
            t=prod_list(fs); out[e:]+=t[:L-e]
    return out
def theta(r):  # (-p;p)_inf (p^r,p^{9-r},p^9;p^9)/(p^4;p^4)
    fs=[(e,1,1) for e in range(1,L)]+[(e,-1,1) for e in range(1,L) if e%9 in (r,9-r,0)]+[(e,-1,-1) for e in range(4,L,4)]
    return prod_list(fs)
print('W22 == (-p;p)Theta1/(p^4;p^4):',all(W(2,2)==theta(1)))
print('W02 == (-p;p)Theta2/(p^4;p^4):',all(W(0,2)==theta(2)))
