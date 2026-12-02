import numpy as np
L=90
def ip(d,n):
    z=np.zeros(L,dtype=object); z[0]=1
    for j in range(1,n+1):
        for k in range(d*j,L): z[k]+=z[k-d*j]
    return z
def mul(a,b): return np.convolve(a,b)[:L]
def brute(b):
    out=np.zeros(L,dtype=object); I1=[ip(1,n) for n in range(25)]; I2=[ip(2,n) for n in range(10)]
    for n1 in range(24):
        for n2 in range(24):
            for n3 in range(10):
                e=n1*n1+n2*n2+2*n3*n3-n1*n2-2*n2*n3+b[0]*n1+b[1]*n2+b[2]*n3
                if e<0 or e>=L: continue
                out[e:]+=mul(mul(I1[n1],I1[n2]),I2[n3])[:L-e]
    return out
def prod(fs):  # list of (e, s, pw): (1 + s q^e)^pw
    z=np.zeros(L,dtype=object); z[0]=1
    for e,s,pw in fs:
        if e>=L: continue
        for _ in range(abs(pw)):
            if pw>0: z=z+s*np.concatenate([np.zeros(e,dtype=object),z[:L-e]])
            else:
                for k in range(e,L): z[k]-=s*z[k-e]
    return z
def theta_m(a,sign):  # Theta_a(sign*q) = prod over n≡a,9-a,0 mod 9 of (1-(sign q)^n)
    return prod([(n,-(sign**n),1) for n in range(1,L) if n%9 in (a,9-a,0)])
mq =prod([(n,1,1) for n in range(1,L,2)])          # (-q;q^2)
mQ =prod([(n,1,1) for n in range(2,L,2)])          # (-q^2;q^2)
iQ =prod([(n,-1,-1) for n in range(2,L,2)])        # 1/(q^2;q^2)
qinf=prod([(n,-1,1) for n in range(1,L)])
phi=np.zeros(L,dtype=object); Psi=np.zeros(L,dtype=object)
for m in range(-10,11):
    if m*m<L: phi[m*m]+=1
    if m*m+m<L: Psi[m*m+m]+=1
def sh(f,e): out=np.zeros(L,dtype=object); out[e:]=f[:L-e]; return out
cases={(-1,1,0):(1,(8,28),4),(1,-1,2):(2,(4,32),2)}
for b,(s,(r1,r2),a) in cases.items():
    U=sh(mul(mul(mq,prod([(n,-1,1) for n in range(1,L) if n%36 in (r1,r2,0)])),iQ),s)
    V=mul(mul(mQ,theta_m(a,-1)),iQ)
    lhs=mul(qinf,brute(b)); rhs=mul(phi,U)+mul(Psi,V)
    print(b,'G8 formula vs triple sum to q^%d:'%(L-1), all(lhs==rhs))
# control: B=0 (G4): U0=(-q;q^2)(q^16,q^20,q^36;q^36)/(q^2;q^2), V0 = q(-q^2;q^2)T/(q^2;q^2), T=sum (-1)^{m(m+1)/2} q^{(9m^2+7m)/2}
T=np.zeros(L,dtype=object)
for m in range(-10,11):
    e=(9*m*m+7*m)//2
    if 0<=e<L: T[e]+=(-1)**((m*(m+1)//2)%2)
U0=mul(mul(mq,prod([(n,-1,1) for n in range(1,L) if n%36 in (16,20,0)])),iQ)
V0=sh(mul(mul(mQ,T),iQ),1)
lhs=mul(qinf,brute((0,0,0))); print('control B=0:',all(lhs==mul(phi,U0)+mul(Psi,V0)))
for b,(s,(r1,r2),a) in cases.items():
    U=sh(mul(mul(mq,prod([(n,-1,1) for n in range(1,L) if n%36 in (r1,r2,0)])),iQ),s)
    V=mul(mul(mQ,theta_m(a,-1)),iQ)
    lhs=mul(qinf,brute(b)); rhs=mul(phi,U)+mul(Psi,V)
    d=[i for i in range(L) if lhs[i]!=rhs[i]]; print(b,'first diffs',d[:4],[(lhs[i],rhs[i]) for i in d[:3]])
