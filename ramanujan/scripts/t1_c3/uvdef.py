import numpy as np, itertools
Lq=40; Lx=12; P=2147483629
def ipm(n):
    z=np.zeros(Lq,dtype=np.int64); z[0]=1
    for j in range(1,n+1):
        for k in range(j,Lq): z[k]=(z[k]+z[k-j])%P
    return z
def pochm(a,step,n):
    z=np.zeros(Lq,dtype=np.int64); z[0]=1
    for i in range(n):
        e=a+step*i
        if e<Lq: z[e:]=(z[e:]-z[:Lq-e])%P
    return z
def cm(a,b): return np.array([int(v)%P for v in np.convolve(a.astype(object),b.astype(object))[:Lq]],dtype=np.int64)
terms={'U':[],'V':[]}
for j in range(10):
    for l in range(10):
        Pq=pochm(1,2,j+l+1)
        e=2*j*j+2*j+l*l
        if e<Lq: terms['U'].append(((j,l),e,cm(cm(Pq,ipm(2*l)),ipm(2*j+1))))
        e=2*j*j+l*l+l
        if e<Lq: terms['V'].append(((j,l),e,cm(cm(Pq,ipm(2*l+1)),ipm(2*j))))
def sym(c): c%=P; return c if c<P//2 else c-P
def mulbinom(S,i,jj,c):
    out=S.copy(); coef=1; k=1
    while i*k<Lx and jj*k<Lq:
        coef=coef*((c-k+1)%P)%P*pow(k,P-2,P)%P
        cf=coef if k%2==0 else (-coef)%P
        out[i*k:,jj*k:]=(out[i*k:,jj*k:]+cf*S[:Lx-i*k,:Lq-jj*k])%P
        k+=1
    return out
def plog(S):
    S=S.copy(); a={}
    for tot in range(1,Lx+Lq):
        for i in range(0,min(tot,Lx-1)+1):
            jj=tot-i
            if jj>=Lq: continue
            c=sym(S[i,jj])
            if c: a[(i,jj)]=c; S=mulbinom(S,i,jj,c)
    return a
for name in 'UV':
    res=[]
    for wj,wl,sh in itertools.product(range(4),range(4),range(-2,3)):
        if (wj,wl)==(0,0): continue
        S=np.zeros((Lx,Lq),dtype=np.int64)
        for (j,l),e,t in terms[name]:
            k=wj*j+wl*l
            # optional extra q-shift sh*k to allow z q^sh deformation: x^k q^{sh*k}
            ee=e+sh*k
            if k<Lx and 0<=ee<Lq: S[k,ee:]=(S[k,ee:]+t[:Lq-ee])%P
            elif ee<0: break
        else:
            if S[0,0]!=1: continue
            a=plog(S); m=max(abs(v) for v in a.values())
            res.append((m,len(a),(wj,wl,sh)))
    res.sort(); print(name,res[:6])
