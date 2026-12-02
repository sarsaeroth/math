exec(open('chk.py').read().split("U0=dsum")[0])
# series in p now (variable = p), x = p^2
def W(a,b,J=12):
    s=[0]*N
    for k in range(J):
        for j in range(J):
            e=k*k+2*j*j+a*k+b*j
            if e<0 or e>=N: continue
            s=add(s,mul(mono(e),mul(poch(2,-1,2,k+j),inv(mul(poch(4,1,4,k),poch(4,1,4,j))))))
    return s
def chainW(a,b,J=12):
    s=[0]*N
    for i in range(J):
        for j in range(i,J):
            e=2*j*j+b*j+3*i*i+a*i
            if e<0 or e>=N: continue
            t=mul(mono(e,(-1)**i),inv(mul(poch(4,1,4,i),mul(poch(1+a,-1,2,i),poch(2,1,2,j-i)))))
            s=add(s,t)
    return mul(pinf(1+a,-1,2),s)
for a,b in [(0,0),(2,2),(0,2),(0,-2)]:
    print(a,b,W(a,b)==chainW(a,b))
def th(a):
    s=[0]*N
    for n in range(-30,31):
        e=(9*n*n-(9-2*a)*n)//2
        if 0<=e<N: s[e]+=(-1)**n
    return s
th3=th(3)
mp=mul(pinf(1,-1,2),pinf(2,-1,2)); ip4=inv(pinf(4,1,4))
print('W00',W(0,0)==mul(mp,mul(th(4),ip4)),'W02-2',W(0,-2)==mul(mp,mul(add(th(2),th3),ip4)))
