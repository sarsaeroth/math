# Test of the claim: for d-regular Gamma on N vertices, G = Gamma[indep s], n=Ns, k=n-j (theta_j>=0):
#   eps_k(G) - k - nu_k(G) = s*sum_{i<=j} theta_i(Gamma) - nu_j(G) - (n-j),  and nu_j(G) <= C(j,2)
# so eps_k - k - nu_k >= s*(sum theta - N) - C(j,2) + j.   Paley graphs.
import numpy as np, itertools
from math import comb
def paley(q):
    sq={(x*x)%q for x in range(1,q)}
    A=np.zeros((q,q),int)
    for a in range(q):
        for b in range(q):
            if a!=b and (a-b)%q in sq: A[a,b]=1
    return A
def run(q,s,j=None):
    A=paley(q); N=q; d=(q-1)//2
    th=np.sort(np.linalg.eigvalsh(A.astype(float)))[::-1]
    if j is None: j=(q+1)//2
    G=np.kron(A,np.ones((s,s),int)); n=N*s
    L=np.diag(G.sum(1))-G; m=G.sum()//2
    lam=np.sort(np.linalg.eigvalsh(L.astype(float)))[::-1]
    k=n-j
    eps=lam[:k].sum()-m
    # nu_k = m - j*d*s + nu_j ; nu_j <= C(j,2)
    nuk_upper=m-j*d*s+comb(j,2)
    formula=s*th[:j].sum()+ (k*d*s - m)   # eps_k predicted
    return dict(q=q,s=s,n=n,k=k,j=j,m=int(m),eps=round(eps,6),eps_formula=round(formula,6),
                nu_k_upper=nuk_upper, violation_lower=round(eps-k-nuk_upper,4),
                predicted_lower=round(s*(th[:j].sum()-N)-comb(j,2)+j,4))
for q,s in [(13,11),(13,12),(17,6),(17,7),(17,12),(29,8),(37,10),(41,12)]:
    print(run(q,s))
