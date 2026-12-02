"""Generalized Nahm sums f_{A,B,C,D} for Sun-Wang Dynkin pairs; exact integer q-series.
Exponents are in units of q^(1/s) where s scales half-integers away."""
import itertools, sys
from fractions import Fraction as F
import numpy as np

CART = {
 'B3': ([[2,-1,0],[-1,2,-2],[0,-1,2]], [2,2,1]),
 'C3': ([[2,-1,0],[-1,2,-1],[0,-2,2]], [1,1,2]),
}
YINV = {'A1': F(1,2), 'T1': F(1)}
COX = {'B3':6,'C3':6,'A1':2,'T1':3}

def poch_inv(d, n, M):
    """series of 1/(q^d;q^d)_n truncated at degree < M (integer coeffs)."""
    s = np.zeros(M, dtype=object); s[0]=1
    for j in range(1,n+1):
        step=d*j
        for k in range(step,M): s[k]+=s[k-step]   # divide by (1-q^step)
    return s

def nahm(X, Y, B=(0,0,0), M=200):
    C, D = CART[X]; y = YINV[Y]
    AD = [[F(C[i][j]*D[j])*y for j in range(3)] for i in range(3)]
    # exponent Q(n) = 1/2 n^T AD n + B.n ; find common denominator
    def Q(n): return sum(F(1,2)*AD[i][j]*n[i]*n[j] for i in range(3) for j in range(3)) + sum(F(B[i])*n[i] for i in range(3))
    den = 1
    for n in itertools.product(range(3),repeat=3):
        den = np.lcm(den, Q(n).denominator)
    den=int(den)
    # work in variable t = q^(1/den); 1/(q^d;q^d)_n becomes 1/(t^{d den};...)
    out = np.zeros(M*den, dtype=object)
    cache={}
    R = int((2*M)**0.5)+3
    for n in itertools.product(range(4*R),repeat=3):
        e = Q(n)*den
        if e >= M*den: continue
        e=int(e)
        term = np.zeros(M*den-e, dtype=object); term[0]=1
        for i in range(3):
            if n[i]==0: continue
            key=(D[i]*den, n[i], M*den)
            if key not in cache: cache[key]=poch_inv(D[i]*den, n[i], M*den)
            p=cache[key][:M*den-e]
            term=np.convolve(term,p)[:M*den-e]
        out[e:]+=term
    return den, out

if __name__=='__main__':
    X,Y=sys.argv[1],sys.argv[2]; M=int(sys.argv[3]) if len(sys.argv)>3 else 60
    den,s=nahm(X,Y,M=M)
    c = F(sum(CART[X][1]))*COX[X]/(COX[X]+COX[Y])
    print(X,Y,'den',den,'c',c,'C=-c/24',-c/24)
    print([int(v) for v in s[:min(len(s),80)]])
