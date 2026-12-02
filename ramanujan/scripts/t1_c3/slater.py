import sys,io,pickle
_o=sys.stdout; sys.stdout=io.StringIO()
from uv import poch, mul, shift, inv, L
sys.stdout=_o
import numpy as np
U,V=pickle.load(open('uv.pkl','rb'))
def ppos(a,step,n):  # prod (1+q^{a+step i})
    z=np.zeros(L,dtype=object); z[0]=1
    for i in range(n):
        e=a+step*i
        if e<L: z=z+np.concatenate([np.zeros(e,dtype=object),z[:L-e]])
    return z
S110=np.zeros(L,dtype=object); S107=np.zeros(L,dtype=object)
for n in range(12):
    den=mul(poch(2,2,2*n+1),poch(1,2,n))
    e=n*(n+2)
    if e<L: S110+=shift(mul(mul(poch(3,6,n),ppos(1,2,n+1)),inv(den)),e)
    e=n*(n+1)
    if e<L: S107+=shift(mul(mul(poch(3,6,n),ppos(2,2,n)),inv(den)),e)
print('S110c sum == U:',all(S110[:110]==U[:110]))
print('S107  sum == V:',all(S107[:110]==V[:110]))
