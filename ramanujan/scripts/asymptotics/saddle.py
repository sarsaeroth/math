"""Exact effective central charge of Nahm-type sums sum q^{1/2 n^T A n}/prod (q^{d_i};q^{d_i})_{n_i}
(positive coefficients) via the real saddle point: 1 - w_i^{d_i} = prod_j w_j^{A_ij},
Phi = -1/2 x^T A x + sum (Li2(1)-Li2(w_i^{d_i}))/d_i  (w=e^{-x}),  c_eff = 6 Phi/pi^2 (in the series variable)."""
import sys; sys.path.insert(0,'../nahm_a1'); sys.path.insert(0,'../t1_c3')
from mpmath import mp, mpf, matrix, findroot, polylog, pi, log, exp, identify, pslq
mp.dps=80
def ceff(A,d,x0=None):
    r=len(d)
    def eqs(*x):
        return [ -sum(A[i][j]*x[j] for j in range(r)) - log(1-exp(-d[i]*x[i])) for i in range(r)]
    x=findroot(eqs, x0 or [mpf(1)]*r)
    Phi=-sum(A[i][j]*x[i]*x[j] for i in range(r) for j in range(r))/2 + sum((polylog(2,1)-polylog(2,exp(-d[i]*x[i])))/d[i] for i in range(r))
    return 6*Phi/pi**2, [exp(-t) for t in x]
def rat(c):
    from fractions import Fraction
    f=Fraction(str(mp.nstr(c,70))).limit_denominator(10000)
    return f, abs(c-mpf(f.numerator)/f.denominator)
if __name__=='__main__':
    tests={'RR':([[2]],[1]),'A1=1/(q)':([[0]],[1])}
    for k,(A,d) in tests.items():
        if k=='A1=1/(q)': continue
        c,w=ceff(A,d); print(k,rat(c)[0],mp.nstr(rat(c)[1],5))
