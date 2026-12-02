# growth exponents of U, V near roots of unity: q = zeta*exp(-eps); report (6 eps/pi^2) log|X|
from mpmath import mp, mpf, mpc, exp, pi, log, fabs, cos, sin
import sys
mp.dps=400
def UV(q,J=None):
    eps=-log(fabs(q)); J=J or int((mp.dps*2.4/eps)**0.5)+5
    Q=q*q
    iQ=[mpc(1)]; 
    for k in range(1,2*J+2): iQ.append(iQ[-1]/(1-Q**k))
    mq=[mpc(1)]
    for n in range(1,3*J+4): mq.append(mq[-1]*(1+q**n))
    qp=[q**(j*j) for j in range(J+1)]
    U=mpc(0);V=mpc(0)
    for k in range(0,int(1.5*J)):
        e0=(k*k)//2 if k%2==0 else (k*k+1)//2
        s=mpc(0)
        for j in range(J+1): s+=qp[j]*iQ[j]*mq[k+j]
        t=q**e0*iQ[k]*s
        if k%2==0: U+=t
        else: V+=t
    return U,V
if __name__=='__main__':
    from fractions import Fraction as Fr
    for den in [1,2,3,4,6,8,9,12,18,36]:
        for num in range(den):
            from math import gcd
            if gcd(num,den)!=1 or (den>2 and num>den//2): continue
            z=mpc(cos(2*pi*num/den),sin(2*pi*num/den))
            out=[]
            vals=[]
            for eps in [mpf(1)/25,mpf(1)/50]:
                U,V=UV(z*exp(-eps)); vals.append((eps,log(fabs(U)),log(fabs(V))))
            (e1,u1,v1),(e2,u2,v2)=vals
            # log ~ A/eps + C  (ignoring log eps): A = (u2-u1)/(1/e2-1/e1)
            cu=(u2-u1)/(1/e2-1/e1)*6/pi**2; cv=(v2-v1)/(1/e2-1/e1)*6/pi**2
            print(num,den,'cU*den^2=',mp.nstr(cu*den*den,8),'cV*den^2=',mp.nstr(cv*den*den,8),flush=True)
