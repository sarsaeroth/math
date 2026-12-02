from base import *
import pickle
U,V=pickle.load(open('uv300.pkl','rb'))
L=598
W=[0]*L
for n in range(300):
    if 2*n<L: W[2*n]+=U[n]
    if n>=1 and 2*n-1<L: W[2*n-1]+=V[n]
def prodser(exps,per,L):
    # prod (1-p^n)^{exps[n%per]}
    s=[0]*L; s[0]=1
    for n in range(1,L):
        e=exps.get(n%per,0)
        for _ in range(abs(e)):
            if e>0:
                for k in range(L-1,n-1,-1): s[k]-=s[k-n]
            else:
                for k in range(n,L): s[k]+=s[k-n]
    return s
if __name__=='__main__':
    ex={}
    for r in [1,3,7,8,11,12,15,16,17]: ex[r]=-1; ex[36-r]=-1
    for r in [14,18,22]: ex[r]=1
    P=prodser(ex,36,L)
    print('W == product to p^%d:'%(L-1), P==W)
    pickle.dump(W,open('W598.pkl','wb'))
    def show(name,s):
        nz=[(i,c) for i,c in enumerate(s[:140]) if c]
        print(name,len(nz),nz[:40])
    mp=lambda a,b: mul(a,b,L)
    m_p_x=prodser({1:-1,2:1,3:-1,0:1},4,L)  # (-p;p^2) = (p^2;p^4)/(p;p^2)
    # check
    show('(-p;p^2)',m_p_x)
    show('W*(x;x)/(-p;x)',mp(mp(W,eta(2,1,L)),prodser({1:1,2:-1,3:1,0:-1},4,L)))
    show('W*(x;x)',mp(W,eta(2,1,L)))
    show('W*(x2;x2)',mp(W,eta(4,1,L)))
    show('W*(x2;x2)/(-p;x)',mp(mp(W,eta(4,1,L)),prodser({1:1,2:-1,3:1,0:-1},4,L)))
    show('W*(p;p)',mp(W,eta(1,1,L)))
    show('W/(-p;p)',mp(mp(W,eta(1,1,L)),eta(2,-1,L)))
    show('W*(x2;x2)/(-p;p)',mp(mp(mp(W,eta(1,1,L)),eta(2,-1,L)),eta(4,1,L)))
