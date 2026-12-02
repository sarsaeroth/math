from entry12 import *
mp.mp.dps=20
x=mp.mpf(2.5); th=mp.mpf(0.3)
for m in (1,7,50):
    print(m,[mp.nstr(inner(m,x,th,N),14) for N in (10,30,100)],flush=True)
