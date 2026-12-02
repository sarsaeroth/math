from uv import poch, mul, shift, ipq, L, inv
from common import plog
import numpy as np
def J(a, kind):  # sum_l q^{l^2 (+l)} (q^a;q^2)_l / (q)_{2l (+1)}
    out=np.zeros(L,dtype=object)
    for l in range(14):
        e=l*l+(l if kind=='V' else 0)
        if e<L: out+=shift(mul(poch(a,2,l),ipq(2*l+(1 if kind=='V' else 0))),e)
    return out
for kind,a0 in (('U',3),('V',3)):
    for j in range(4):
        f=J(a0+2*j,kind); c0,a=plog(f[:60])
        print(kind,j,[str(x) for x in a[1:30]])
