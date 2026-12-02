from fractions import Fraction as F
import itertools
L=30
def mulser(a,b):
    out=[F(0)]*L
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:L-i]): out[i+j]+=x*y
    return out
def onepl(c,e):
    s=[F(0)]*L; s[0]+=1
    if e<L: s[e]+=c
    return s
z=F(2)
lhs=[F(0)]*L
for n in range(-10,11):
    e=n*(3*n+1)//2
    if 0<=e<L: lhs[e]+=z**(3*n)-z**(-3*n-1)
# try sign variants: (q, s1 z, s1 q/z; q)(q z^2, q/z^2; q^2)
for s1,s2 in itertools.product((1,-1),(1,-1)):
    rhs=[F(0)]*L; rhs[0]=F(1)
    for k in range(1,L): rhs=mulser(rhs,onepl(-1,k))
    for k in range(0,L): rhs=mulser(rhs,onepl(-s1*z,k))
    for k in range(1,L): rhs=mulser(rhs,onepl(-s1/z,k))
    for k in range(1,L,2): rhs=mulser(rhs,onepl(-s2*z*z,k))
    for k in range(1,L,2): rhs=mulser(rhs,onepl(-s2/(z*z),k))
    print('variant (q,%sz,%sq/z;q)(%sqz^2,%sq/z^2;q^2):'%('-' if s1==1 else '+','-' if s1==1 else '+','' if s2==1 else '-','' if s2==1 else '-'), lhs==rhs)
