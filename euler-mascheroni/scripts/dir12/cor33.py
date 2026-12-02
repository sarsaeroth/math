exec(open('wp_gamma.py').read().split("for p,M in")[0])
def Lz(p,N,n):   # sum_k B_k (n+k-1)!  mod p^N
    mod=p**N; K=int((N+8)*p/(p-1))*p+8*p
    B=[F(0)]*(K+1); B[0]=F(1)
    for k in range(K): B[k+1]=(B[k]+(B[k-p+1] if k-p+1>=0 else 0))/(k+1)
    s=sum((B[k]*fact(n+k-1) for k in range(K+1)),F(0))
    num,den=s.numerator,s.denominator; e=vp(den,p); ev=vp(abs(num),p) if num else 99
    if ev<e: return ("neg val",ev-e)
    num//=p**e; den//=p**e; return num*pow(den,-1,mod)%mod
for p,N in [(3,15),(5,10)]:
    G=gamma_prime_shapiro(p,N)
    for n in (1,2,p,2*p):
        a=n//p
        pred = 0 if n%p else ((-1)**a*p**(a-1)*fact(a-1)*G)%p**N
        print(p,n,"computed",Lz(p,N,n),"predicted",pred)
