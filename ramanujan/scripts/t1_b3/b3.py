import numpy as np, sys, pickle
sys.path.insert(0,'../t1_c3'); from common import plog
L=200
def poch(a,step,n):
    z=np.zeros(L,dtype=object); z[0]=1
    for i in range(n):
        e=a+step*i
        if e<L: z=z-np.concatenate([np.zeros(e,dtype=object),z[:L-e]])
    return z
def inv(f):
    g=np.zeros(L,dtype=object); g[0]=1
    for n in range(1,L): g[n]=-sum(f[k]*g[n-k] for k in range(1,n+1))
    return g
def mul(a,b): return np.convolve(a,b)[:L]
def shift(f,e):
    out=np.zeros(L,dtype=object)
    if 0<=e<L: out[e:]=f[:L-e]
    return out
C={}
def iq(d,n):
    if (d,n) not in C: C[(d,n)]=inv(poch(d,d,n))
    return C[(d,n)]
def qbQ(n,k): return mul(mul(poch(2,2,n),iq(2,k)),iq(2,n-k))
OFF=40
def UV(b2,b3,N3=30):
    beta=-b2//2
    U=np.zeros(L,dtype=object); V=np.zeros(L,dtype=object)
    for n3 in range(N3):
        c=n3+beta
        base=iq(1,n3)
        for k in range(c+1):
            l=k//2
            if k%2==0: e=n3*n3+b3*n3+2*(k*k-c*k-l*l)
            else: e=n3*n3+b3*n3+2*(k*k-c*k-l*l-l)
            if e+OFF>=L: continue
            t=shift(mul(base,qbQ(c,k)),e+OFF)
            if k%2==0: U+=t
            else: V+=t
    return U,V
def brute(b2,b3,R=16):
    out=np.zeros(L,dtype=object)
    for n1 in range(R):
        for n2 in range(R):
            for n3 in range(2*R):
                e=2*n1*n1+2*n2*n2+n3*n3-2*n1*n2-2*n2*n3+b2*n2+b3*n3
                if e<0 or e>=L: continue
                out+=shift(mul(mul(iq(2,n1),iq(2,n2)),iq(1,n3)),e)
    return out
phi=np.zeros(L,dtype=object); Psi=np.zeros(L,dtype=object)
for m in range(-12,13):
    if 2*m*m<L: phi[2*m*m]+=1
    if 2*(m*m+m)<L: Psi[2*(m*m+m)]+=1
res={}
for b in [(0,0),(0,1),(0,-1),(0,2),(-2,1),(-2,2),(-2,3),(-2,0)]:
    U,V=UV(*b)
    if b in [(0,0),(-2,2)]:
        f=brute(*b); lhs=mul(poch(2,2,L),f); rhs=mul(phi,U)+mul(Psi,V)
        print('check',b, all(lhs[:110]==rhs[OFF:OFF+110]), 'low terms', [i-OFF for i in range(OFF) if rhs[i]])
    res[b]=(U,V)
    for name,g in (('U',U),('V',V)):
        nz=[i for i in range(L) if g[i]]; lo=nz[0]
        c0,a=plog(list(g[lo:lo+150])); lo-=OFF
        ok=all(x.denominator==1 and abs(x)<=3 for x in a[1:150])
        per=None
        if ok:
            a=[int(x) for x in a]
            for P in range(1,73):
                if all(a[n]==a[n-P] for n in range(P+1,150)): per=P; break
        print(b,name,'lo',lo,'c0',c0,'bounded' if ok else 'unbounded','period',per, ([a[n] for n in range(1,per+1)] if per else ''))
pickle.dump(res,open('b3.pkl','wb'))
