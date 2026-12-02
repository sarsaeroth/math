from fractions import Fraction as F
L=40
def mulser(a,b): 
    out=[F(0)]*L
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:L-i]): out[i+j]+=x*y
    return out
def onepl(c,e):  # 1 + c q^e  (e>=0)
    s=[F(0)]*L; s[0]+=1
    if e<L: s[e]+=c
    return s
for z in (F(2),F(3)):
    lhs=[F(0)]*L
    for n in range(-10,11):
        e=n*(3*n+1)//2
        if 0<=e<L: lhs[e]+=z**(3*n)-z**(-3*n-1)
    rhs=[F(0)]*L; rhs[0]=F(1)
    for k in range(1,L): rhs=mulser(rhs,onepl(-1,k))           # (q;q)
    for k in range(0,L): rhs=mulser(rhs,onepl(z,k))            # (-z;q)
    for k in range(1,L): rhs=mulser(rhs,onepl(1/z,k))          # (-q/z;q)
    for k in range(1,L,2): rhs=mulser(rhs,onepl(-z*z,k))       # (q z^2;q^2)
    for k in range(1,L,2): rhs=mulser(rhs,onepl(-1/(z*z),k))   # (q/z^2;q^2)
    print('z=',z,'QPI holds to q^%d:'%L, lhs==rhs)
