import numpy as np, sys
sys.path.insert(0,'../t1_c3'); from common import plog
exec(open('b3.py').read().split('phi=np.zeros')[0])
def UVpar(b2,b3,N3=30):
    beta=-b2//2
    out={}
    for key in [('U',0),('U',1),('V',0),('V',1)]: out[key]=np.zeros(L,dtype=object)
    for n3 in range(N3):
        c=n3+beta; base=iq(1,n3)
        for k in range(c+1):
            l=k//2
            e=n3*n3+b3*n3+2*(k*k-c*k-l*l-(l if k%2 else 0))
            if e+OFF>=L: continue
            out[('U' if k%2==0 else 'V',n3%2)]+=shift(mul(base,qbQ(c,k)),e+OFF)
    return out
for b in [(0,0),(-2,2)]:
    o=UVpar(*b)
    for key,g in o.items():
        nz=[i for i in range(L) if g[i]]; lo=nz[0]
        c0,a=plog(list(g[lo:lo+140]))
        ok=all(x.denominator==1 and abs(x)<=3 for x in a[1:len(a)])
        print(b,key,'lo',lo-OFF,'c0',c0,'bounded' if ok else 'unbounded',[str(x) for x in a[1:30]])
