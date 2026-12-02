import sys,io
_o=sys.stdout; sys.stdout=io.StringIO()
from uv import poch, mul, shift, ipq, inv, L, U
sys.stdout=_o
from common import plog, ip
import numpy as np
IP2={}
def ip2(n):
    if n not in IP2: IP2[n]=ip(2,n,L)
    return IP2[n]
def mq(n): # 1/(-q;q^2)_n
    z=np.zeros(L,dtype=object); z[0]=1
    for i in range(n):
        e=2*i+1
        if e<L:
            f=np.zeros(L,dtype=object); f[0]=1; f[e]=1; z=mul(z,inv(f))
    return z
MQ={}
def mqc(n):
    if n not in MQ: MQ[n]=mq(n)
    return MQ[n]
def D(n):
    out=np.zeros(L,dtype=object)
    for p in range(max(n,1),12):
        e=2*p*p-2*p
        if e>=L: break
        f=np.zeros(L,dtype=object); f[0]=1
        if 2*p<L: f[2*p]=-1
        out+=shift(mul(mul(f,ip2(p-n)),mqc(p)),e)
    return out
mqinf=np.zeros(L,dtype=object); mqinf[0]=1   # (-q;q^2)_inf
for i in range(L):
    e=2*i+1
    if e<L: mqinf=mqinf+np.concatenate([np.zeros(e,dtype=object),mqinf[:L-e]])
tot=np.zeros(L,dtype=object)
Ds=[D(n) for n in range(8)]
for n in range(8):
    e=n*n
    if e<L: tot+=shift(mul(ipq(2*n),Ds[n]),e)
print('transformation check U == (-q;q^2)_inf * sum:', all(mul(mqinf,tot)[:60]==U[:60]))
for n in range(4):
    d=Ds[n]; nz=[k for k in range(L) if d[k]]; lo=nz[0]
    c0,a=plog(list(d[lo:lo+50])); print('D',n,'lo',lo,c0,[str(x) for x in a[1:26]])
