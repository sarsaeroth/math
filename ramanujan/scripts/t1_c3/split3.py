import numpy as np, itertools
L=60; b=(0,-1,2)
def ip(d,n):
    z=np.zeros(L,dtype=object); z[0]=1
    for j in range(1,n+1):
        for k in range(d*j,L): z[k]+=z[k-d*j]
    return z
def prodser():
    z=np.zeros(L,dtype=object); z[0]=3
    for m,e in ((3,-2),(6,-1),(1,2),(2,1)):   # 3 (q3)^2(q6)/((q)^2(q2)) : divide by (q^m)^{-e}...
        for _ in range(abs(e)):
            for k in range(m,L,m):
                pass
    return z
# product via exponents: f = 3 * prod (1-q^n)^{-c_n}, c_n = 2 [n] + [2|n] - 2[3|n] - [6|n]
c=[0]+[2+(n%2==0)-2*(n%3==0)-(n%6==0) for n in range(1,L)]
P=np.zeros(L,dtype=object); P[0]=3
for n in range(1,L):
    for _ in range(c[n]):
        for k in range(n,L): P[k]+=P[k-n]
terms=[]
for n in itertools.product(range(22),repeat=3):
    n1,n2,n3=n; e=n1*n1+n2*n2+2*n3*n3-n1*n2-2*n2*n3+b[0]*n1+b[1]*n2+b[2]*n3
    if e>=L: continue
    t=np.zeros(L,dtype=object); t[e]=1
    for d,m in zip((1,1,2),n):
        if m: t=np.convolve(t,ip(d,m))[:L]
    terms.append((n,t))
S=sum(t for n,t in terms); print('S==prod',all(S==P))
target=P//3
for w in itertools.product(range(3),repeat=3):
    for mod in (2,3):
        parts=[sum((t for n,t in terms if sum(a*x for a,x in zip(w,n))%mod==r), np.zeros(L,dtype=object)) for r in range(mod)]
        ok=[all(p==target) for p in parts]
        if any(ok): print(w,mod,ok)
d=[k for k in range(L) if S[k]!=P[k]]; print('first diff',d[:5], S[:10], P[:10])
