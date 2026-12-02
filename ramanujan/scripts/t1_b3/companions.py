# W_{b3}(p) = sum p^{k^2+2j^2+2 b3 (k+j)} (-x;x)_{k+j}/((x^2;x^2)_k(x^2;x^2)_j); (Q)_inf f_{(0,0,b3)} = even part of phi(p) W_{b3}(p)
import sys
from verify import Wser, prodser, mul, eta
from wprod import plog
L=160
for b3 in [1,2,-1]:
    W=Wser(L,2*b3,2*b3)
    lead=next(i for i,c in enumerate(W) if c)
    Wn=W[lead:]
    a=plog(Wn[:100])
    print('b3',b3,'lead',lead,W[lead],'product exponents:',[str(t) for t in a[1:60]])
    for name,s in [('W*(p4;p4)/(-p;p)',mul(mul(mul(W,eta(1,1,L),L),eta(2,-1,L),L),eta(4,1,L),L)),
                   ('W*(x;x)/(-px;x)',mul(mul(W,eta(2,1,L),L),mul(prodser({1:1,2:-1,3:1,0:0},4,L),[1,1]+[0]*(L-2),L),L))]:
        print('   ',name,[(i,c) for i,c in enumerate(s[:130]) if c][:30])
