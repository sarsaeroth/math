# Claims tested: with C = exp(-z - z^p/p) and Lambda(h) = sum_a (-1)^a p^{a-1} (a-1)! h_{ap-1}:
#   Lambda(C) = 1,   Lambda(C/(1+z)) = W_p,   Lambda((C-1)/z) = Gamma_p'(0)
exec(open('wp_gamma.py').read().split("for p,M in")[0])
def tozp(s,p,mod):
    num,den=s.numerator,s.denominator; e=vp(den,p); assert num==0 or vp(abs(num),p)>=e
    return (num//p**e)*pow(den//p**e,-1,mod)%mod
for p,N in [(3,40),(5,30),(7,25),(11,20)]:
    mod=p**N; A=int((N+8)*p/(p-1))+8; top=A*p+2
    C=[F(0)]*(top+1); C[0]=F(1)
    for k in range(top): C[k+1]=-(C[k]+(C[k-p+1] if k-p+1>=0 else 0))/(k+1)
    h1=C
    h2=[sum(C[j]*(-1)**(m-j) for j in range(m+1)) for m in range(top)]   # C/(1+z)
    h3=[C[m+1] for m in range(top)]                                       # (C-1)/z
    Lam=lambda h: tozp(sum((F((-1)**a*p**(a-1)*fact(a-1))*h[a*p-1] for a in range(1,A+1)),F(0)),p,mod)
    print(p, "Lambda(C)=",Lam(h1), " Lambda(C/(1+z))==W_p:",Lam(h2)==W(p,N), " Lambda((C-1)/z)==Gamma_p'(0):",Lam(h3)==gamma_prime_shapiro(p,N))
