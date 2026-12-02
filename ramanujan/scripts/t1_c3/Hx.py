import sys,io
_o=sys.stdout; sys.stdout=io.StringIO()
from uv import poch, mul, shift, ipq, L
sys.stdout=_o
from common import plog
import numpy as np
qinf=poch(1,1,L)
def H(m):
    # (q)_inf * sum_{n2,n3} q^{n2(n2+m) - n2(2n3+1) + 2n3^2+2n3}/((q)_{n2}(q)_{n2+m}(q^2;q^2)_{n3}), m>=0
    out=np.zeros(L+40,dtype=object)
    for n2 in range(30):
        for n3 in range(16):
            e=n2*(n2+m)-n2*(2*n3+1)+2*n3*n3+2*n3
            if e>=L: continue
            t=mul(mul(ipq(n2),ipq(n2+m)),ip2(n3))
            out[e+40:e+40+L]+=t[:L] if e+40+L<=L+40 else t[:L+40-(e+40)]
    return out
from common import ip
IP2={}
def ip2(n):
    if n not in IP2: IP2[n]=ip(2,n,L)
    return IP2[n]
for m in range(0,4):
    h=H(m); nz=[k for k in range(len(h)) if h[k]]; lo=nz[0]
    s=mul(np.array(list(h[lo:lo+L])+[0]*max(0,L-len(h[lo:lo+L])),dtype=object),qinf)
    c0,a=plog(s[:50]); print('m',m,'lowest q^%d'%(lo-40),'coef',c0,[str(x) for x in a[1:30]])
