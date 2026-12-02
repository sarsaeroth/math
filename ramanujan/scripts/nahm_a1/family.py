"""Sun-Wang (X,A1) Nahm sums for X=B_r,C_r via Euler collapse over an independent set.
Series in p=q^{1/2}. f = sum_n p^{1/2 n^T G n}/prod (p^{G_ii};p^{G_ii})_{n_i}, G = C(X)D(X) = 2*Gram."""
import numpy as np, itertools, sys
def G_of(X,r):
    G=[[0]*r for _ in range(r)]
    if X=='C':
        g=[2]*(r-1)+[4]
        for i in range(r-1): G[i][i+1]=G[i+1][i]=-1
        G[r-2][r-1]=G[r-1][r-2]=-2
    elif X=='B':
        g=[4]*(r-1)+[2]
        for i in range(r-1): G[i][i+1]=G[i+1][i]=-2
    elif X=='A':
        g=[2]*r
        for i in range(r-1): G[i][i+1]=G[i+1][i]=-1
    elif X=='D':
        g=[2]*r
        for i in range(r-2): G[i][i+1]=G[i+1][i]=-1
        G[r-3][r-1]=G[r-1][r-3]=-1
    for i in range(r): G[i][i]=g[i]
    return G
def mul(a,b,L): return np.convolve(a,b)[:L]
def onep(L,e,s=1):
    z=np.zeros(L,dtype=object); z[0]=1
    if e<L: z[e]+=s
    return z
def pinf(L,a,g,s=1):
    z=np.zeros(L,dtype=object); z[0]=1
    e=a
    while e<L:
        # multiply by (1+s p^e)
        z[e:]=z[e:]+s*z[:L-e].copy() if s==1 else z[e:]-z[:L-e].copy()
        e+=g
    return z
def inv_poch(L,g,n):
    z=np.zeros(L,dtype=object); z[0]=1
    for j in range(1,n+1):
        st=g*j
        for k in range(st,L): z[k]+=z[k-st]
    return z
def nahm(X,r,L,Rmul=3,b=None,jfilter=None):
    G=G_of(X,r)
    b=b or [0]*r
    I=list(range(r-1,-1,-2)); J=[j for j in range(r) if j not in I]   # include last node in I
    cacheP={}
    out=np.zeros(L,dtype=object)
    R=int(Rmul*np.sqrt(2*L))+6
    for nJ in itertools.product(range(R),repeat=len(J)):
        n=dict(zip(J,nJ))
        if jfilter and not jfilter(nJ): continue
        E=sum(G[i][j]*n[i]*n[j] for i in J for j in J)//2 if True else 0
        E2=sum(G[i][j]*n[i]*n[j] for i in J for j in J)
        assert E2%2==0; E=E2//2+sum(b[j]*n[j] for j in J)
        sh=0
        for i in I:
            g=G[i][i]; a=g//2+b[i]+sum(G[i][j]*n[j] for j in J)
            while a<0: sh+=a; a+=g
        if E+sh>=L: continue
        fin=np.zeros(L,dtype=object); fin[0]=1; shift=0; ok=True
        factor=1
        for i in I:
            g=G[i][i]; a=g//2+b[i]+sum(G[i][j]*n[j] for j in J)
            while a<=0:
                if a==0: factor*=2
                else:
                    shift+=a; fin=mul(fin,onep(L,-a),L)
                a+=g
            key=(a,g)
            if key not in cacheP: cacheP[key]=pinf(L,a,g)
            fin=mul(fin,cacheP[key],L)
        tot=E+shift
        if tot>=L: continue
        assert tot>=0
        for j in J:
            key=('i',G[j][j],n[j])
            if key not in cacheP: cacheP[key]=inv_poch(L,G[j][j],n[j])
            fin=mul(fin,cacheP[key],L)
        out[tot:]+=factor*fin[:L-tot]
    return out
def brute(X,r,L):
    G=G_of(X,r); out=np.zeros(L,dtype=object); R=int(np.sqrt(2*L))+4
    for n in itertools.product(range(R),repeat=r):
        e=sum(G[i][j]*n[i]*n[j] for i in range(r) for j in range(r))//2
        if e>=L: continue
        t=np.zeros(L-e,dtype=object); t[0]=1
        for i in range(r): t=mul(t,inv_poch(L-e,G[i][i],n[i]),L-e)
        out[e:]+=t
    return out
if __name__=='__main__':
    for X in 'CB':
        for r in (2,3,4):
            a=nahm(X,r,40); b=brute(X,r,40); print(X,r,all(a==b), list(a[:12]))
