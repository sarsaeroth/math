import numpy as np, itertools, sys
P=2147483647
L=160; KMAX=26
def poch_inv(d,n):
    z=[0]*L; z[0]=1
    for j in range(1,n+1):
        s=d*j
        for k in range(s,L): z[k]=(z[k]+z[k-s])%P
    return z
def mul(a,b):
    out=[0]*L
    for i,x in enumerate(a):
        if x:
            for j in range(L-i): out[i+j]=(out[i+j]+x*b[j])%P
    return out
IQ={n:poch_inv(2,n) for n in range(20)}
IQ1={n:poch_inv(1,n) for n in range(KMAX+6)}
# a_k = (1/(q)_k) * sum_{n1,n2} q^{2n1^2+2n2^2+k^2-2n1n2-2n2k}/((Q)_{n1}(Q)_{n2})
def a(k):
    s=[0]*L
    for n1 in range(14):
        for n2 in range(20):
            e=2*n1*n1+2*n2*n2+k*k-2*n1*n2-2*n2*k
            if e<0: raise SystemExit('neg')
            if e>=L: continue
            t=mul(IQ[n1],IQ[n2])
            for i in range(L-e): s[e+i]=(s[e+i]+t[i])%P
    return mul(s,IQ1[k])
A=[a(k) for k in range(KMAX+5)]
def solve(r,J,T,K0=0):
    # unknowns c[i][j][t]: p_i = sum_{j<=J,t<=T} c q^t (q^k)^j ; eq: sum_i p_i(q^k) a_{k+i} = 0
    unk=[(i,j,t) for i in range(r+1) for j in range(J+1) for t in range(T+1)]
    rows=[]
    for k in range(K0,KMAX):
        for s in range(0,L-40):
            row=[]
            for (i,j,t) in unk:
                e=s-t-j*k
                row.append(A[k+i][e] if 0<=e<L else 0)
            rows.append(row)
    # gaussian elimination mod P to find nullspace dimension
    M=[r_[:] for r_ in rows]; n=len(unk); piv=[]; rk=0
    for c in range(n):
        pr=None
        for rr in range(rk,len(M)):
            if M[rr][c]%P: pr=rr; break
        if pr is None: continue
        M[rk],M[pr]=M[pr],M[rk]; inv=pow(M[rk][c],P-2,P)
        M[rk]=[(x*inv)%P for x in M[rk]]
        for rr in range(len(M)):
            if rr!=rk and M[rr][c]:
                f=M[rr][c]; M[rr]=[(x-f*y)%P for x,y in zip(M[rr],M[rk])]
        piv.append(c); rk+=1
    return n-rk, n, len(rows)
for r in (1,2,3):
    for J in (1,2,3):
        for T in (2,4,6):
            d,n,m=solve(r,J,T)
            print('order',r,'deg q^k',J,'deg q',T,'unknowns',n,'nullity',d, flush=True)
            if d>0: sys.exit()
