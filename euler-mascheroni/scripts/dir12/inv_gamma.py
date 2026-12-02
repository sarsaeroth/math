# Claim tested: Gamma_p'(0) * sum_{a>=1} (-1)^a p^{a-1} (a-1)! [z^{ap-1}] exp(-z - z^p/p)  = 1   in Z_p
exec(open('wp_gamma.py').read().split("for p,M in")[0])
def check(p,N):
    mod=p**N; G=gamma_prime_shapiro(p,N)
    A=int((N+8)*p/(p-1))+8; top=A*p+1
    C=[F(0)]*(top+1); C[0]=F(1)          # C = exp(-z - z^p/p):  C' = -(1+z^{p-1}) C
    for k in range(top): C[k+1]=-(C[k]+(C[k-p+1] if k-p+1>=0 else 0))/(k+1)
    s=sum((F((-1)**a*p**(a-1)*fact(a-1))*C[a*p-1] for a in range(1,A+1)),F(0))
    num,den=s.numerator,s.denominator; e=vp(den,p); assert vp(abs(num),p)>=e
    num//=p**e; den//=p**e; sv=num*pow(den,-1,mod)%mod
    return G*sv%mod
for p,N in [(3,40),(5,30),(7,25),(11,20)]:
    print(p,N,"product mod p^N =",check(p,N))
