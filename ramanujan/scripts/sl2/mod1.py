# S-transform of the (C3,T1) functions: fit F_a(-1/tau) against the eight parity pieces of Y_c(tau/4).
from modlib import *
import random
random.seed(1)
taus=[mpc(random.uniform(-0.4,0.4),random.uniform(0.8,1.4)) for _ in range(12)]
funcs=[(lambda t,c=c,par=par: piece(c,par,t/4)) for c in (1,2,3,4) for par in (0,1)]
names=[(c,par) for c in (1,2,3,4) for par in (0,1)]
from mpmath import sin, nstr
for a in (1,2,3,4):
    x,res=lstsq(funcs,lambda t:FC(a,-1/t),taus)
    print('a=%d'%a,'residual',nstr(res,3))
    for nm,v in zip(names,x):
        if abs(v)>1e-25: print('    piece',nm,nstr(v,25), ' ratio to (2/3)sin(2pi a c/9):',nstr(v/(mpf(2)/3*sin(2*pi*a*nm[0]/9)),20))
