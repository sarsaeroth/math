import sys,io,pickle
_o=sys.stdout; sys.stdout=io.StringIO()
from uv import poch, mul, shift, inv, L
sys.stdout=_o
from common import plog
import numpy as np
U,V=pickle.load(open('uv.pkl','rb'))
def ppos(a,step,n):
    z=np.zeros(L,dtype=object); z[0]=1
    for i in range(n):
        e=a+step*i
        if e<L: z=z+np.concatenate([np.zeros(e,dtype=object),z[:L-e]])
    return z
def I(k):
    out=np.zeros(L,dtype=object)
    for a in range(12):
        e=2*a*a-2*a+4*k*a
        if e>=L: break
        f=np.zeros(L,dtype=object); f[0]=1
        if 2*k+2*a<L: f[2*k+2*a]-=1
        out+=shift(mul(f,inv(mul(poch(2,2,a),ppos(2*k+1,2,a)))),e)
    return out
tot=np.zeros(L,dtype=object)
Is=[I(k) for k in range(8)]
for k in range(8):
    e=3*k*k-2*k
    if e<L: tot+=shift(mul(Is[k],inv(mul(poch(2,2,k),poch(2,4,k)))),e)
mq=ppos(1,2,L)
print('U == (-q;q^2)_inf * sum_k ... :',all(mul(mq,tot)[:100]==U[:100]))
for k in range(4):
    d=Is[k]; nz=[i for i in range(L) if d[i]]; lo=nz[0]
    c0,a=plog(list(d[lo:lo+50])); print('I',k,'lo',lo,'c0',c0,[str(x) for x in a[1:30]])
