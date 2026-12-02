# exact truncated power series checks of chain forms / closed forms used in the revised preprint
N=70
def mul(a,b):
    c=[0]*N
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:N-i]):
                if y: c[i+j]+=x*y
    return c
def inv(a):
    assert a[0]==1
    b=[0]*N; b[0]=1
    for n in range(1,N):
        b[n]=-sum(a[k]*b[n-k] for k in range(1,n+1))
    return b
def mono(e,c=1):
    s=[0]*N
    if 0<=e<N: s[e]=c
    return s
def add(a,b): return [x+y for x,y in zip(a,b)]
def sc(a,c): return [c*x for x in a]
def poch(a_exp,a_sign,base,n):  # prod_{i<n} (1 - sign*q^{a_exp+base*i})
    s=mono(0)
    for i in range(n):
        s=mul(s,add(mono(0),mono(a_exp+base*i,-a_sign)))
    return s
def pinf(a_exp,sign,base): return poch(a_exp,sign,base,N)
qq=lambda n: poch(1,1,1,n)       # (q;q)_n
qQ=lambda n: poch(1,1,2,n)       # (q;q^2)_n
QQ=lambda n: poch(2,1,2,n)       # (Q;Q)_n
q4=lambda n: poch(4,1,4,n)
def dsum(f,J=12):
    s=[0]*N
    for j in range(J):
        for l in range(J):
            t=f(j,l)
            if t: s=add(s,t)
    return s
def term(e,num,den):
    if e>=N: return None
    return mul(mono(e),mul(num,inv(den)))
U0=dsum(lambda j,l: term(2*j*j+l*l,qQ(j+l),mul(qq(2*l),qq(2*j))))
V0=dsum(lambda j,l: term(1+2*j*j+2*j+l*l+l,qQ(j+l+1),mul(qq(2*l+1),qq(2*j+1))))
Uc=dsum(lambda j,l: term(2*j*j+2*j+l*l,qQ(j+l+1),mul(qq(2*l),qq(2*j+1))))
Vc=dsum(lambda j,l: term(2*j*j+l*l+l,qQ(j+l+1),mul(qq(2*l+1),qq(2*j))))
U2=dsum(lambda j,l: term(2*j*j+2*j+(l+1)**2,qQ(j+l+1),mul(qq(2*l+1),qq(2*j+1))))
V2=dsum(lambda j,l: term(2*j*j+l*l+l,qQ(j+l),mul(qq(2*l),qq(2*j))))
U1=dsum(lambda j,l: term(2+2*j*j+4*j+l*l+2*l,qQ(j+l+1),mul(qq(2*l+1),qq(2*j+1))))
V1=dsum(lambda j,l: term(2*j*j+2*j+l*l+l,qQ(j+l),mul(qq(2*l),qq(2*j))))
def theta(a,P,sgnP):  # Theta_a(P) with P = sgnP * q^P
    s=[0]*N
    for n in range(-30,31):
        e=(9*n*n-(9-2*a)*n)//2
        if 0<=P*e<N: s[P*e]+= (-1)**n * (sgnP**e)
    return s
mq2=pinf(1,-1,2)   # (-q;q^2)
mQ=pinf(2,-1,2)    # (-q^2;q^2)
Qinf=pinf(2,1,2)
iQ=inv(Qinf)
def Uform(s,a): return mul(mono(s),mul(mq2,mul(theta(a,4,1),iQ)))
def Vform(s,a): return mul(mono(s),mul(mQ,mul(theta(a,1,-1),iQ)))
for name,lhs,rhs in [('U0',U0,Uform(0,4)),('V0',V0,Vform(1,1)),('Uc',Uc,Uform(0,3)),('Vc',Vc,Vform(0,3)),
                     ('U2',U2,Uform(1,2)),('V2',V2,Vform(0,4)),('U1',U1,Uform(2,1)),('V1',V1,Vform(0,2))]:
    print(name, lhs==rhs)
# chain forms for companion: Uc = (-q;Q) sum_j x^{j^2+j}(1-x^{j+1}) sum_k x^{k^2} b0_k/(x)_{j+1-k}, b0 = x^{C(k,2)}/((x)_k (x;x^2)_k), x=q^2
xx=lambda n: QQ(n); xx2=lambda n: poch(2,1,4,n)
chain=[0]*N
for j in range(8):
    for k in range(j+2):
        e=2*(j*j+j)+2*(k*k)+k*(k-1)
        if e>=N: continue
        t=mul(mono(e),mul(add(mono(0),mono(2*(j+1),-1)),inv(mul(xx(k),mul(xx2(k),xx(j+1-k))))))
        chain=add(chain,t)
print('Uc chain', mul(mq2,chain)==Uc)
chain=[0]*N
for j in range(8):
    for k in range(j+1):
        e=2*j*j+3*k*k-2*k
        if e>=N: continue
        chain=add(chain,mul(mono(e),inv(mul(q4(k),mul(qQ(k),xx(j-k))))))
print('Vc chain', mul(mQ,chain)==Vc)
