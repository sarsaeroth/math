from saddle import *
import family as F, t1
from mpmath import sin, sqrt, findpoly, cos
from fractions import Fraction as Fr
L=lambda z: polylog(2,z)+log(z)*log(1-z)/2
L1=pi**2/6
worst=0
for r in range(2,31):
    # C_r: w_k = sin t/sin((k+1)t), k<r ; w_r = sqrt(sin t), t=pi/(2r+2)
    t=pi/(2*r+2); G=F.G_of('C',r); d=[G[i][i] for i in range(r)]
    w=[sin(t)/sin((k+1)*t) for k in range(1,r)]+[sqrt(sin(t))]
    res=max(abs(1-w[i]**d[i]-mp.fprod(w[j]**G[i][j] for j in range(r))) for i in range(r))
    Phi=sum(L(1-w[i]**d[i])/d[i] for i in range(r))
    e1=abs(2*Phi/L1 - mpf(r*(2*r-1))/(2*(r+1)))
    # B_r: w_k = 1/sqrt(k+1)
    G=F.G_of('B',r); d=[G[i][i] for i in range(r)]
    w=[1/sqrt(k+1) for k in range(1,r+1)]
    res2=max(abs(1-w[i]**d[i]-mp.fprod(w[j]**G[i][j] for j in range(r))) for i in range(r))
    Phi=sum(L(1-w[i]**d[i])/d[i] for i in range(r))
    e2=abs(2*Phi/L1 - mpf(r)/2)
    worst=max(worst,res,e1,res2,e2)
print('closed forms r=2..30: worst residual',mp.nstr(worst,3))
# B-family step identity L(x^2)=2L(x)-2L(x/(1+x)), and Kirillov identity
print('step',max(abs(L(x**2)-2*L(x)+2*L(x/(1+x))) for x in [mpf(1)/k for k in range(2,40)]+[mpf('0.37'),mpf('0.81')]))
print('Kirillov',max(abs(sum(L(sin(pi/(n+3))**2/sin((j+1)*pi/(n+3))**2) for j in range(1,n+1))-L1*2*n/(n+3)) for n in range(1,40)))
# T1 saddle points: exact algebraic forms
for k,(A,d) in {'C3T1':(t1.GC3,t1.DC3),'B3T1':(t1.GB3,t1.DB3),'G2T1':(t1.GG2,t1.DG2)}.items():
    c,w=ceff(A,d)
    print(k,[findpoly(x,9,maxcoeff=10**6) for x in w])
