"""Lost notebook p.335 Entry 1.2 (Berndt-Li-Zaharescu 'The Final Problem', eq. (1.10)):
sum_{n>=1} F(x/n) cos(2 pi n th) = 1/4 - x log(2 sin(pi th))
     + (1/2) sqrt(x) sum_{m>=1} sum_{n>=0} [ I1(4pi sqrt(m(n+th)x))/sqrt(m(n+th)) + I1(4pi sqrt(m(n+1-th)x))/sqrt(m(n+1-th)) ]
I1 = -Y1 - (2/pi) K1.  Ramanujan's order: inner n, outer m."""
import mpmath as mp, sys
mp.mp.dps = 30
def I1(z): return -mp.bessely(1,z) - 2/mp.pi*mp.besselk(1,z)
def F(y):
    return y-mp.mpf(1)/2 if y==mp.floor(y) else mp.floor(y)
def lhs(x,th):
    s=0; n=1
    while n<=x: s+=F(mp.mpf(x)/n)*mp.cos(2*mp.pi*n*th); n+=1
    return s
def inner(m,x,th,N):
    """sum_{n>=0} f(n+th)+f(n+1-th), f(u)=I1(4pi sqrt(m u x))/sqrt(m u); EM tail from N."""
    f=lambda u: I1(4*mp.pi*mp.sqrt(m*u*x))/mp.sqrt(m*u)
    s=mp.fsum(f(n+th)+f(n+1-th) for n in range(N))
    for a in (th,1-th):
        u0=N+a; V=4*mp.pi*mp.sqrt(m*u0*x)
        integ=-(mp.bessely(0,V)+2/mp.pi*mp.besselk(0,V))/(2*mp.pi*m*mp.sqrt(x))
        d1=mp.diff(f,u0,1); d3=mp.diff(f,u0,3); d5=mp.diff(f,u0,5)
        s+=integ+f(u0)/2-d1/12+d3/720-d5/30240
    return s
if __name__=='__main__':
    x=mp.mpf(sys.argv[1]); th=mp.mpf(sys.argv[2]); M=int(sys.argv[3]); N=int(sys.argv[4])
    target=lhs(x,th)-mp.mpf(1)/4+x*mp.log(2*mp.sin(mp.pi*th))
    print('x',x,'theta',th,' target (LHS - 1/4 + x log 2sin) =',mp.nstr(target,15))
    tot=0; partial=[]
    for m in range(1,M+1):
        Sm=inner(m,x,th,N); tot+=Sm
        val=mp.sqrt(x)/2*tot; partial.append(val)
        if m<=10 or m%50==0: print(m,'S_m',mp.nstr(Sm,10),' (sqrt x/2)*partial',mp.nstr(val,12),flush=True)
    import pickle; pickle.dump([str(p) for p in partial],open('partial_%s_%s.pkl'%(sys.argv[1],sys.argv[2]),'wb'))
