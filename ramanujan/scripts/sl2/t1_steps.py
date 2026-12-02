# Task 1: step-by-step exact verification (power series to q^{N-1}) of the proofs for (C3,T1), b=(-1,1,0),(1,-1,2).
import qs, sys
from qs import *
qs.N=int(sys.argv[1]) if len(sys.argv)>1 else 110
N=qs.N
IQ={}
def iq(n,d=1):
    if (n,d) not in IQ: IQ[(n,d)]=ipoch(d,d,n)
    return IQ[(n,d)]
PO={}
def po(a,d,n,sign=-1):
    k=(a,d,n,sign)
    if k not in PO: PO[k]=poch(a,d,n,sign)
    return PO[k]
def brute(b):
    out=zero(); R=int(3*N**0.5)+6
    for n3 in range(R):
        for n2 in range(R):
            for n1 in range(R):
                e=n1*n1+n2*n2+2*n3*n3-n1*n2-2*n2*n3+b[0]*n1+b[1]*n2+b[2]*n3
                assert e>=0
                if e>=N: continue
                out+=shift(mul(mul(iq(n1),iq(n2)),iq(n3,2)),e)
    return out
phi=theta(lambda m:m*m,lambda m:1); Psi=theta(lambda m:m*m+m,lambda m:1)
qinf=poch(1,1)
R=int(N**0.5)+3
def dsum(ex,num,den):   # sum_{j,l} q^{ex(j,l)} (q;q^2)_{num(j,l)} / ((q)_{den1}(q)_{den2})
    out=zero()
    for j in range(R):
        for l in range(R):
            e=ex(j,l)
            if e>=N: continue
            d1,d2=den(j,l)
            out+=shift(mul(mul(po(1,2,num(j,l)),iq(d1)),iq(d2)),e)
    return out
# ---- S1: Durfee double sums
D={}
D[(-1,1,0)]=(dsum(lambda j,l:2*j*j+2*j+(l+1)**2, lambda j,l:j+l+1, lambda j,l:(2*l+1,2*j+1)),
             dsum(lambda j,l:2*j*j+l*l+l,        lambda j,l:j+l,   lambda j,l:(2*l,2*j)))
D[(1,-1,2)]=(dsum(lambda j,l:2*j*j+4*j+l*l+2*l+2, lambda j,l:j+l+1, lambda j,l:(2*l+1,2*j+1)),
             dsum(lambda j,l:2*j*j+2*j+l*l+l,    lambda j,l:j+l,   lambda j,l:(2*l,2*j)))
for b,(U,V) in D.items():
    f=brute(b)
    print('S1',b,'(q)_inf f_b = phi U + Psi V :',eq(mul(qinf,f),mul(phi,U)+mul(Psi,V)))
# ---- S2: Chu-Vandermonde + Euler forms.  base x=Q=q^2.
def chain_form(pref_sign_a, lead, t, beta):
    # lead * (-q^{a};Q)_inf * sum_j Q^{j^2+t j} sum_k Q^{k^2+t k} beta_k / (Q;Q)_{j-k}
    out=zero()
    for j in range(R):
        for k in range(j+1):
            e=2*(j*j+t*j)+2*(k*k+t*k)
            if e>=N: continue
            out+=shift(mul(beta(k),iq(j-k,2)),e)
    return shift(mul(poch(pref_sign_a,2,sign=+1),out),lead)
# beta's (as series in q):
bU1=lambda k: shift(mul(iq(k,2),ipoch(2,4,k+1)),k*k+k)                 # x^{(k^2+k)/2}/((x)_k (x;x^2)_{k+1}), a=x
bU2=lambda k: shift(mul(iq(k,2),ipoch(2,4,k+1)),k*k-k)                 # x^{(k^2-k)/2}/((x)_k (x;x^2)_{k+1}), a=x^2
bV1=lambda k: shift(mul(ipoch(1,2,k),iq(k,4)),k*k)                     # q^{k^2}/((q;Q)_k (Q^2;Q^2)_k), a=1
def bV2(k):                                                            # q^{k^2-2k}/(...), a=Q ; exponent -1 at k=1
    return ('neg',k)
S2={}
S2[(-1,1,0)]=(chain_form(1,1,1,bU1), chain_form(2,0,0,bV1))
S2U2=chain_form(1,2,2,bU2)
# V for (1,-1,2): handle negative exponent k^2-2k=-1 at k=1 by folding into total exponent
def V2form():
    out=zero()
    for j in range(R):
        for k in range(j+1):
            e=2*(j*j+j)+2*(k*k+k)+k*k-2*k
            if e>=N: continue
            out+=shift(mul(mul(ipoch(1,2,k),iq(k,4)),iq(j-k,2)),e)
    return mul(poch(2,2,sign=+1),out)
S2[(1,-1,2)]=(S2U2,V2form())
for b in D:
    print('S2',b,'U:',eq(D[b][0],S2[b][0]),' V:',eq(D[b][1],S2[b][1]))
# ---- S5: Bailey lemma output
def Th(a,p=1,neg=False):
    if neg: return theta(lambda n:(9*n*n-(9-2*a)*n)//2, lambda n:(-1)**(n+(9*n*n-(9-2*a)*n)//2))
    return theta(lambda n:p*(9*n*n-(9-2*a)*n)//2, lambda n:(-1)**n)
pre_U=mul(poch(1,2,sign=+1),ipoch(2,2)); pre_V=mul(poch(2,2,sign=+1),ipoch(2,2))
F={(-1,1,0):(shift(mul(pre_U,Th(2,4)),1), mul(pre_V,Th(4,neg=True))),
   (1,-1,2):(shift(mul(pre_U,Th(1,4)),2), mul(pre_V,Th(2,neg=True)))}
for b in D:
    print('S5',b,'U closed:',eq(D[b][0],F[b][0]),' V closed:',eq(D[b][1],F[b][1]))
# explicit alpha-sums
x=lambda e:2*e
aU1=theta(lambda m:2*(9*m*m+5*m),lambda m:(-1)**m); aU2=theta(lambda m:2*(9*m*m+7*m),lambda m:(-1)**m)
print('S5 theta forms:',eq(aU1,Th(2,4)),eq(aU2,Th(1,4)))
print('ALL to q^%d'%(N-1))
