import pickle, numpy as np
d=pickle.load(open('../t1_c3/t1_L300.pkl','rb'))
def get(k='B3T1'):
    return [int(x) for x in d[k]]
def mul(a,b,L=None):
    L=L or min(len(a),len(b)); c=[0]*L
    for i,x in enumerate(a[:L]):
        if x:
            for j in range(L-i):
                y=b[j]
                if y: c[i+j]+=x*y
    return c
def eta(m,e,L):
    # (q^m;q^m)_inf^e
    s=[0]*L; s[0]=1
    for n in range(m,L,m):
        if e>0:
            for _ in range(e):
                for k in range(L-1,n-1,-1): s[k]-=s[k-n]
        else:
            for _ in range(-e):
                for k in range(n,L): s[k]+=s[k-n]
    return s
def etaq(dic,L):
    s=[0]*L; s[0]=1
    for m,e in dic.items(): s=mul(s,eta(m,e,L),L)
    return s
