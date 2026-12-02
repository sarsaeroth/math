import sys,io
_o=sys.stdout; sys.stdout=io.StringIO()
from uv import poch, mul, shift, ipq, L
sys.stdout=_o
from common import plog
import numpy as np
def K(l,kind):
    out=np.zeros(L,dtype=object)
    for j in range(10):
        if kind=='U': e=2*j*j+2*j; t=mul(poch(2*l+1,2,j+1),ipq(2*j+1))
        else: e=2*j*j; t=mul(poch(2*l+3,2,j),ipq(2*j))
        if e<L: out+=shift(t,e)
    return out
for kind in 'UV':
    for l in range(4):
        f=K(l,kind); c0,a=plog(f[:60]); print(kind,l,c0,[str(x) for x in a[1:30]])
