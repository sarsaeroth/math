# Test: (1) S_t(X) = k f - uN + S_u(X^c), u = C(N-1,k-1) - t
#       (2) uN - [C(N,k) - g_k(T-u)] == C(u,2)+(k-1)u exactly for which u
import sys; from common import *
random.seed(1)
worst=0
for k,N in [(2,6),(3,6),(3,7),(4,7),(4,8),(5,8)]:
    allf=list(itertools.combinations(range(N),k)); T=comb(N-1,k-1)
    for trial in range(40):
        p=random.random()
        X=[F for F in allf if random.random()<p]; Xc=[F for F in allf if F not in set(X)]
        sx=spec(X,k); sc=spec(Xc,k)
        for u in range(0,T+1):
            t=T-u
            lhs=sx[:t].sum(); rhs=k*len(X)-u*N+sc[:u].sum()
            worst=max(worst,abs(lhs-rhs))
print("max |S_t(X) - (kf - uN + S_u(X^c))| =",worst)
for k in range(2,8):
    for N in range(k+1,16):
        T=comb(N-1,k-1)
        ok=[u for u in range(0,T+1) if u*N-(comb(N,k)-g(T-u,k))==comb(u,2)+(k-1)*u]
        bad=[u for u in range(0,T+1) if u*N-(comb(N,k)-g(T-u,k))>comb(u,2)+(k-1)*u]
        # expect ok == range(0,N-k+2) and never bad
        mx=max(i for i in range(T+1) if all(j in ok for j in range(i+1)))
        if mx!=min(T,N-k+1) or bad: print("k,N",k,N,"largest initial ok u",mx,"N-k+1",N-k+1,"bad",bad[:5])
print("drop formula checked")
