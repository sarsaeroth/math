exec(open('chk.py').read().split("for name,lhs,rhs")[0])
x=lambda n: QQ(n)
def b1(k): return mul(mono(k*(k-1)),inv(mul(QQ(k),poch(2,1,4,k))))       # x^{C(k,2)}/((x)_k (x;x^2)_k), x=q^2
def b2(k): return mul(mono(k*k),inv(mul(q4(k),qQ(k))))                     # beta2(-q)
def b3(k): return mul(mono(k*k),inv(mul(q4(k),poch(3,1,2,k))))             # beta3(-q)
def chain(wj,wk,beta,J=9):
    s=[0]*N
    for j in range(J):
        for k in range(j+1):
            e=wj(j)+wk(k)
            if e>=N: continue
            s=add(s,mul(mono(e),mul(beta(k),inv(x(j-k)))))
    return s
P=lambda e,c=1: mono(e,c)
mq=pinf(1,-1,2); mx=pinf(2,-1,2)
one_minus=lambda e: add(mono(0),mono(e,-1))
res={}
res['U0']=mul(mq,chain(lambda j:2*j*j,lambda k:2*k*k,b1))==U0
res['V0']=mul(mul(P(1),mx),mul(inv(one_minus(1)),chain(lambda j:2*j*j+2*j,lambda k:2*k*k+2*k,b3)))==V0
res['U2']=mul(mul(P(1),mq),chain(lambda j:2*j*j+2*j,lambda k:2*k*k+2*k,lambda k: mul(one_minus(2*k+2),b1(k+1))))==U2
res['V2']=mul(mx,chain(lambda j:2*j*j,lambda k:2*k*k,b2))==V2
res['U1']=mul(mul(P(2),mq),chain(lambda j:2*j*j+4*j,lambda k:2*k*k+2*k,lambda k: mul(one_minus(2*k+2),b1(k+1))))==U1
res['V1']=mul(mx,chain(lambda j:2*j*j+2*j,lambda k:2*k*k,b2))==V1
res['Vc']=mul(mx,chain(lambda j:2*j*j,lambda k:2*k*k-2*k,b2))==Vc
print(res)
