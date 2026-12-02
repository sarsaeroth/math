# A1 analogue at rank 3 (exact series check).  r = q^{1/4}, P = q^{1/2} = r^2.
# Claim: f^{(B3,A1)}_{B=0}(q) = part with even r-exponent of  A(r) = (r^2;r^2)^6 / ((r;r)^3 (r^8;r^8)^3) = (-r;r)^3 (r^2;r^2)^3/(r^8;r^8)^3.
# A(r) is (up to r^{-5/8} and 2 sqrt2) the S-image of the first term eta(4t)^6/(eta(t)^3 eta(8t)^3) of the (C3,A1) Theorem 1, read at tau/2.
import qs, sys
from qs import *
NP=int(sys.argv[1]) if len(sys.argv)>1 else 100
qs.N=2*NP+2
def pw(f,n):
    z=one()
    for _ in range(n): z=mul(z,f)
    return z
A=mul(mul(pw(poch(2,2),6),pw(ipoch(8,8),3)),pw(ipoch(1,1),3))
qs.N=NP
R=int(NP**0.5)+4
I4=[ipoch(4,4,n) for n in range(2*R)]; I2=[ipoch(2,2,n) for n in range(3*R)]
f0=zero()
for n1 in range(2*R):
    for n2 in range(2*R):
        t=mul(I4[n1],I4[n2])
        for n3 in range(3*R):
            e=2*n1*n1+2*n2*n2+n3*n3-2*n1*n2-2*n2*n3
            if e<NP: f0+=shift(mul(t,I2[n3]),e)
print('f^{B3,A1}_0(P) == even part of A(r), to P^%d:'%(NP-1), all(f0[n]==A[2*n] for n in range(NP)))
