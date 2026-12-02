"""Double-precision vectorized version of entry12.inner (validated against mpmath)."""
import numpy as np, sys
from scipy.special import y0,y1,k0,k1
def I1(v): return -y1(v)-2/np.pi*k1(v)
def I1p(v): return -y0(v)+2/np.pi*k0(v)-I1(v)/v
def inner(m,x,th,N):
    c=4*np.pi*np.sqrt(m*x)
    s=0.0
    for a in (th,1-th):
        u=np.arange(N)+a; v=c*np.sqrt(u)
        s+=np.sum(I1(v)/np.sqrt(m*u))
        u0=N+a; V=c*np.sqrt(u0)
        f0=I1(V)/np.sqrt(m*u0)
        # f(u)=I1(c sqrt u)/sqrt(m u); f'(u)= [I1'(V) c/(2 sqrt u0) ]/sqrt(m u0) - I1(V)/(2 sqrt m u0^{3/2})
        fp=I1p(V)*c/(2*np.sqrt(u0))/np.sqrt(m*u0) - I1(V)/(2*np.sqrt(m)*u0**1.5)
        integ=-(y0(V)+2/np.pi*k0(V))/(2*np.pi*m*np.sqrt(x))
        s+=integ+f0/2-fp/12
    return s
if __name__=='__main__':
    x=float(sys.argv[1]); th=float(sys.argv[2]); m0=int(sys.argv[3]); m1=int(sys.argv[4]); N=int(sys.argv[5])
    out=np.array([inner(m,x,th,max(N,int(60*m*x)+2000)) for m in range(m0,m1)])
    np.save('S_%s_%s_%d_%d.npy'%(sys.argv[1],sys.argv[2],m0,m1),out)
