import numpy as np, sys, itertools
sys.path.insert(0,'../t1_c3'); from common import plog
exec(open('b3.py').read().split('def UV(')[0])   # helpers + OFF
L2=L
def pieces(b1,b2,b3,N3=30):
    # (Q)_inf f = sum_{n3} q^{n3^2+b3 n3}/(q)_{n3} sum_k Q^{k^2-ck}[c,k]_Q sum_m Q^{m^2+(k+b1/2) m}, c=n3+(b1+b2)/2
    h=b1//2; out={'U':np.zeros(L,dtype=object),'V':np.zeros(L,dtype=object)}
    for n3 in range(N3):
        c=n3+(b1+b2)//2
        if c<0: return None
        base=iq(1,n3)
        for k in range(c+1):
            kk=k+h
            if kk%2==0: l=kk//2; th=-l*l; key='U'
            else: l=(kk-1)//2; th=-l*(l+1); key='V'
            e=n3*n3+b3*n3+2*(k*k-c*k+th)
            if e+OFF>=L or e+OFF<0: 
                if e+OFF<0: return None
                continue
            out[key]+=shift(mul(base,qbQ(c,k)),e+OFF)
    return out
for b1,b2,b3 in itertools.product((-2,0,2),(-2,0,2),range(-2,4)):
    o=pieces(b1,b2,b3)
    if o is None: continue
    res=[]
    for key in 'UV':
        g=o[key]; nz=[i for i in range(L) if g[i]]
        if not nz: res.append(key+':0'); continue
        lo=nz[0]; c0,a=plog(list(g[lo:lo+130]))
        ok=all(x.denominator==1 and abs(x)<=3 for x in a[1:])
        res.append(f"{key}:{'BOUNDED' if ok else '-'}")
    if any('BOUNDED' in r for r in res): print((b1,b2,b3),res)
print('scan done')
