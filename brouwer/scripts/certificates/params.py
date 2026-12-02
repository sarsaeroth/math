import sys
import os
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.environ.get("CERT_DATA", HERE)
from functools import lru_cache
sys.path.insert(0, os.path.join(HERE, '..', 'checks'))
from common import g as gk
@lru_cache(None)
def Ed(n,k,f,d):
    if n==0: return min(f*(f-1), max(d-1,0)*k*f) if True else 0
    m=0
    for dp in range(2, 2+max(min(d,f)-1,0)):
        m=max(m, min((dp-1)*k*f, dp*(dp-1)+4*max(f-dp,0)+Ed(n-1,k,max(f-dp,0),dp)))
    return min(f*(f-1), m)
cases={'B34':(3,4,{6:10,7:15,8:21}),'B46':(4,6,{8:17,9:26,10:36}),'B47':(4,7,{10:29,11:39,12:50}),
 'B57':(5,7,{9:27}),'B58':(5,8,{10:26,11:39,12:55}),'B68':(6,8,{10:38}),'B69':(6,9,{11:37,12:57}),'B710':(7,10,{12:51})}
for nm,(k,t,em) in cases.items():
    g=gk(t,k); K=g-t; n=1
    def R(f): return (k-1)*f+g-k*t
    def Emax(f):
        e=min(Ed(n,k,f,max(f-K-1,0)), f*(f-1))
        if f in em: e=min(e, 2*(em[f]-1))
        return e
    # find f1 >= max window+1 s.t. h0,h1 hold and window ok
    ok=None
    for f1 in range(g+1, 200):
        win=all(t*(f-t)*Emax(f) <= f*R(f)**2 for f in range(g+1,f1))
        if not win: continue
        h0 = t*(f1-t)*(f1-1) <= ((k-1)*f1+g-k*t)**2
        h1 = 0 <= 2*((k-1)**2-t)*f1 + 2*(k-1)*(g-k*t) + t*(t+1)
        hA = t < (k-1)**2
        if h0 and h1 and hA: ok=f1; break
    print(nm, 'g',g,'K',K,'f1',ok, [ (f, t*(f-t)*Emax(f) <= f*R(f)**2) for f in range(g+1,(ok or g+12))])
