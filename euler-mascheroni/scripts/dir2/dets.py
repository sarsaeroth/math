import sys; sys.path.insert(0, '.')
from rivoal_forms import form
from fractions import Fraction as Fr
def det3(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0]))
F = [None] + [form(n) for n in range(1, 62)]
zero = [n for n in range(1, 60) if det3(F[n], F[n+1], F[n+2]) == 0]
print("n with det(L_n,L_{n+1},L_{n+2})=0 for n<60:", zero)
import math
for n in (5,10,20,30,40,50,59):
    d = det3(F[n], F[n+1], F[n+2]); print(n, "log|det| =", round(math.log(abs(d.numerator))-math.log(d.denominator),1))
