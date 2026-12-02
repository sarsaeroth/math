# Exact model check.  V_C basis (a=1..4):  Fh_a = u_a F_a,  Hp_a, Hm_a = sqrt2 * v_a * (4-dissection pieces of g_{c(a)} at p=q^{1/4})
# Claim: v(-1/tau) = (S3 (x) S9) v,  v(tau+1) = (T3 (x) T9) v.   Also the analogous statement for V_B.
from modlib import *
import random, mpmath, sys
from mpmath import sin, nstr, sqrt
random.seed(11)
cof={1:4,2:1,3:3,4:2}; par={1:0,2:1,3:1,4:0}
u={1:1,2:-1,3:1,4:-1}; v={1:1,2:1,3:-1,4:-1}
# j-index of the piece with T3-eigenvalue e(3/8) resp. e(-1/8):  exponent of H_{c,j} is (j-lam_c)/4
def jsel(a,target):
    c=cof[a]
    for j in (par[c],par[c]+2):
        ex=(Fr(j)-lam[c])/4-C3[a]['C']
        if (ex-target)%1==0: return j
    raise ValueError
JP={a:jsel(a,Fr(3,8)) for a in cof}; JM={a:jsel(a,Fr(-1,8)) for a in cof}
print('c(a):',cof,' j for e(3/8):',JP,' j for e(-1/8):',JM)
r2=sqrt(2)
def vec(t):
    return [u[a]*FC(a,t) for a in (1,2,3,4)]+[r2*v[a]*piece4(cof[a],JP[a],t/4) for a in (1,2,3,4)]+[r2*v[a]*piece4(cof[a],JM[a],t/4) for a in (1,2,3,4)]
S3=matrix([[0,1/r2,1/r2],[1/r2,mpf(1)/2,-mpf(1)/2],[1/r2,-mpf(1)/2,mpf(1)/2]])
S9=matrix(4,4)
for a in range(1,5):
    for b in range(1,5): S9[a-1,b-1]=mpf(2)/3*sin(8*pi*a*b/9)
T3=[Fr(0),Fr(3,8),Fr(-1,8)]; T9=[Fr(5,9),Fr(2,9),Fr(1,3),Fr(8,9)]
def kron(A,B):
    M=matrix(A.rows*B.rows,A.cols*B.cols)
    for i in range(A.rows):
        for j in range(A.cols):
            for k in range(B.rows):
                for l in range(B.cols): M[i*B.rows+k,j*B.cols+l]=A[i,j]*B[k,l]
    return M
S=kron(S3,S9)
Tex=[x+y for x in T3 for y in T9]
errS=errT=0
for _ in range(6):
    t=mpc(random.uniform(-0.45,0.45),random.uniform(0.85,1.3))
    v0=matrix(vec(t)); v1=matrix(vec(-1/t)); v2=matrix(vec(t+1))
    errS=max(errS,mpmath.norm(S*v0-v1)/mpmath.norm(v1))
    errT=max(errT,max(abs(v2[i]-e(mpf(Tex[i].numerator)/Tex[i].denominator)*v0[i])/abs(v0[i]) for i in range(12)))
print('V_C: max rel. error S-law:',nstr(errS,3),'  T-law:',nstr(errT,3))
Tm=mpmath.diag([e(mpf(x.numerator)/x.denominator) for x in Tex])
print('S^2-1:',nstr(mpmath.norm(S*S-mpmath.eye(12)),3),' (ST)^3-1:',nstr(mpmath.norm((S*Tm)**3-mpmath.eye(12)),3))
print('S9^2-1:',nstr(mpmath.norm(S9*S9-mpmath.eye(4)),3),' S3^2-1:',nstr(mpmath.norm(S3*S3-mpmath.eye(3)),3))
