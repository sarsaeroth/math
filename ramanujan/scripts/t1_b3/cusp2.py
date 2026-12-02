from cusp import *
from mpmath import matrix, lu_solve, qp
import sys
mp.dps=500
def fval(q):
    U,V=UV(q); Q=q*q
    phi=sum(Q**(m*m) for m in range(-200,201)); psi=sum(Q**(m*m+m) for m in range(-200,201))
    return U,V,(phi*U+psi*V)/qp(Q)
if __name__=='__main__':
  dens=[int(x) for x in sys.argv[1:]] or [1,2,3,4,6,8,12]
  from math import gcd
  for den in dens:
    for num in range(den):
        if gcd(num,den)!=1 or (den>2 and num>den//2): continue
        z=mpc(cos(2*pi*num/den),sin(2*pi*num/den))
        E=[mpf(1)/40,mpf(1)/60,mpf(1)/90]
        rows=[];rhs=[[],[],[]]
        for eps in E:
            vals=fval(z*exp(-eps))
            rows.append([1/eps,log(eps),1])
            for i in range(3): rhs[i].append(log(fabs(vals[i])))
        M=matrix(rows)
        res=[]
        for i in range(3):
            s=lu_solve(M,matrix(rhs[i])); res.append((mp.nstr(s[0]*6/pi**2*den*den,7),mp.nstr(s[1],4)))
        print(num,den,'U',res[0],'V',res[1],'f',res[2],flush=True)
