import sys, numpy as np
from fractions import Fraction as F
sys.path.insert(0,'.')
import nahm as N

def nahm_AD(AD, D, B, M):
    r=len(D)
    import itertools
    def Q(n): return sum(F(1,2)*AD[i][j]*n[i]*n[j] for i in range(r) for j in range(r))+sum(F(B[i])*n[i] for i in range(r))
    den=1
    for n in itertools.product(range(3),repeat=r): den=int(np.lcm(den,Q(n).denominator))
    L=M*den; out=np.zeros(L,dtype=object); cache={}
    R=int((2*M)**0.5)*3+6
    for n in itertools.product(range(R),repeat=r):
        e=Q(n)*den
        if e>=L: continue
        e=int(e); term=np.zeros(L-e,dtype=object); term[0]=1
        for i in range(r):
            if n[i]==0: continue
            key=(D[i]*den,n[i],L)
            if key not in cache: cache[key]=N.poch_inv(D[i]*den,n[i],L)
            term=np.convolve(term,cache[key][:L-e])[:L-e]
        out[e:]+=term
    return den,out

def prod_exps(s, K):
    """a_n with s = prod (1-q^n)^{-a_n}, s[0]=1."""
    s=[int(x) for x in s[:K]]; a=[0]*K
    cur=s[:]
    # iterative: log-derivative method
    # n*s_n = sum_{k=1}^n b_k s_{n-k}, b_k = sum_{d|k} d a_d
    b=[0]*K
    for n in range(1,K):
        b[n]=n*cur[n]-sum(b[k]*cur[n-k] for k in range(1,n))
    for n in range(1,K):
        a[n]=(b[n]-sum(d*a[d] for d in range(1,n) if n%d==0))//n
        assert (b[n]-sum(d*a[d] for d in range(1,n) if n%d==0))%n==0
    return a[1:]

if __name__=='__main__':
    # test: (T1,G2) -> KR1, expect 1/(q,q3,q6,q8;q9)
    AD=[[F(2),F(3)],[F(3),F(6)]]
    den,s=nahm_AD(AD,[1,3],[0,0],40)
    print('KR1 exps', prod_exps(s,40))
