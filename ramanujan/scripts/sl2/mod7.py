# Exact model check for V_B (closure of the (B3,T1) functions), variable tau = tau_B, q = e(tau), p = q^{1/2}.
# Basis, c = 1..4, a(c) = (4,1,3,2):
#   Eh_c  = eps_c * E_c(tau),            E_c = p^{-lam_c} * (parity-par_c part of g_c(p)),  par = (0,1,1,0)
#   Fp_c  = sqrt2 * del_c * (part of F_{a(c)}(tau/2) with T-exponent = exponent(E_c) + 1/4)
#   Fm_c  = sqrt2 * del_c * (the other part, exponent(E_c) - 1/4)
# Claim: w(-1/tau) = (S3 (x) S9') w,  w(tau+1) = (T3' (x) T9') w,  S9'_{cc'} = (2/3) sin(10 pi c c'/9),
#        T3' = diag(1, i, -i),  T9' = diag e((7,19,15,31)/36).
from modlib import *
import random, mpmath
from mpmath import sin, nstr, sqrt
random.seed(3)
par={1:0,2:1,3:1,4:0}; acof={1:4,2:1,3:3,4:2}; kP={1:1,2:1,3:1,4:0}
eps={1:1,2:-1,3:1,4:-1}; dl={1:-1,2:-1,3:1,4:1}
def Fpiece(a,k,t):
    C=C3[a]['C']; ph=e(-mpf(C.numerator)/C.denominator/2)
    return (FC(a,t/2)+(-1)**k*ph*FC(a,(t+1)/2))/2
r2=sqrt(2)
def vec(t):
    return [eps[c]*piece(c,par[c],t/2) for c in (1,2,3,4)]+[r2*dl[c]*Fpiece(acof[c],kP[c],t) for c in (1,2,3,4)]+[r2*dl[c]*Fpiece(acof[c],1-kP[c],t) for c in (1,2,3,4)]
S3=matrix([[0,1/r2,1/r2],[1/r2,mpf(1)/2,-mpf(1)/2],[1/r2,-mpf(1)/2,mpf(1)/2]])
S9=matrix(4,4)
for a in range(1,5):
    for b in range(1,5): S9[a-1,b-1]=mpf(2)/3*sin(10*pi*a*b/9)
T3=[Fr(0),Fr(1,4),Fr(-1,4)]; T9=[Fr(7,36),Fr(19,36),Fr(15,36),Fr(31,36)]
S=matrix(12,12)
for i in range(3):
    for j in range(3):
        for k in range(4):
            for l in range(4): S[4*i+k,4*j+l]=S3[i,j]*S9[k,l]
Tex=[x+y for x in T3 for y in T9]
errS=errT=0
for _ in range(6):
    t=mpc(random.uniform(-0.45,0.45),random.uniform(0.85,1.3))
    v0=matrix(vec(t)); v1=matrix(vec(-1/t)); v2=matrix(vec(t+1))
    errS=max(errS,mpmath.norm(S*v0-v1)/mpmath.norm(v1))
    errT=max(errT,max(abs(v2[i]-e(mpf(Tex[i].numerator)/Tex[i].denominator)*v0[i])/abs(v0[i]) for i in range(12)))
print('V_B: max rel. error S-law:',nstr(errS,3),'  T-law:',nstr(errT,3))
Tm=mpmath.diag([e(mpf(x.numerator)/x.denominator) for x in Tex])
print('S^2-1:',nstr(mpmath.norm(S*S-mpmath.eye(12)),3),' (ST)^3-1:',nstr(mpmath.norm((S*Tm)**3-mpmath.eye(12)),3))
print('exponents*36:',[str(x*36) for x in Tex])
