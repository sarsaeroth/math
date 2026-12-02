import numpy as np, sys
sys.path.insert(0,'../t1_c3'); from common import plog
L=160
def poch(a,step,n):
    z=np.zeros(L,dtype=object); z[0]=1
    for i in range(n):
        e=a+step*i
        if e<L: z=z-np.concatenate([np.zeros(e,dtype=object),z[:L-e]])
    return z
def inv(f):
    g=np.zeros(L,dtype=object); g[0]=f[0]
    for n in range(1,L): g[n]=-sum(f[k]*g[n-k] for k in range(1,n+1))
    return g
def mul(a,b): return np.convolve(a,b)[:L]
IQ={}
def iq(n):
    if n not in IQ: IQ[n]=inv(poch(1,1,n))
    return IQ[n]
def qbin(n,k): return mul(mul(poch(1,1,n),iq(k)),iq(n-k))
OFF=20
def UV(b1,b2,b3,N3=14):
    U=np.zeros(L,dtype=object); V=np.zeros(L,dtype=object)
    for n3 in range(N3):
        c=2*n3-b1-b2
        base=inv(poch(2,2,n3))
        for k in range(c+1):
            kk=k+b1
            if kk%2==0: l=kk//2; th=-l*l; tgt='U'
            else: l=(kk-1)//2; th=-l*(l+1); tgt='V'
            e=2*n3*n3+b3*n3+k*k-c*k+th+OFF
            if e>=L: continue
            assert e>=0
            t=mul(base,qbin(c,k)); s=np.zeros(L,dtype=object); s[e:]=t[:L-e]
            if tgt=='U': U+=s
            else: V+=s
    return U,V
def brute(b):
    out=np.zeros(L,dtype=object)
    for n1 in range(13):
        for n2 in range(13):
            for n3 in range(10):
                e=n1*n1+n2*n2+2*n3*n3-n1*n2-2*n2*n3+b[0]*n1+b[1]*n2+b[2]*n3+OFF
                if e<0 or e>=L: continue
                t=mul(mul(iq(n1),iq(n2)),inv(poch(2,2,n3))); out[e:]+=t[:L-e]
    return out
phi=np.zeros(L,dtype=object); Psi=np.zeros(L,dtype=object)
for m in range(-13,14):
    if m*m<L: phi[m*m]+=1
    if m*m+m<L: Psi[m*m+m]+=1
for b in [(-1,1,0),(1,-1,2)]:
    U,V=UV(*b); f=brute(b)
    print(b,'Durfee check:',all((mul(poch(1,1,L),f)[:120])==(mul(phi,U)+mul(Psi,V))[:120]))
    for name,g in (('U',U),('V',V)):
        nz=[i for i in range(L) if g[i]]; lo=nz[0]
        c0,a=plog(list(g[lo:lo+110]))
        ok=all(x.denominator==1 and abs(x)<=3 for x in a[1:])
        print('  ',name,'lo',lo-OFF,'c0',c0,'PRODUCT' if ok else '-',[str(x) for x in a[1:40]])
    W=[0]*(4*L)
    for n in range(L): W[4*n+1]+=U[n]; W[4*n]+=V[n]
    nz=[i for i,v in enumerate(W) if v]; lo=nz[0]; c0,a=plog(W[lo:lo+300])
    print('   4-dissection W: ', 'PRODUCT' if all(x.denominator==1 and abs(x)<=3 for x in a[1:]) else '-')
    nzf=[i for i in range(L) if f[i]]; lo=nzf[0]; c0,a=plog(list(f[lo:lo+110]))
    print('   f itself: lo',lo-OFF,'c0',c0,'PRODUCT' if all(x.denominator==1 and abs(x)<=3 for x in a[1:]) else '-')
