from base import *
import pickle, sys
sys.path.insert(0,'../t1_c3')
from fractions import Fraction as Fr
U,V=pickle.load(open('uv300.pkl','rb'))
L=300
W=[0]*(2*L)
for n in range(L):
    W[2*n]+=U[n]
    if n>=1: W[2*n-1]+=V[n]
print(W[:40])
def plog(f):
    f=[Fr(x) for x in f]; N=len(f); g=[Fr(0)]*N
    for n in range(1,N): g[n]=n*f[n]-sum(g[k]*f[n-k] for k in range(1,n))
    a=[Fr(0)]*N
    for n in range(1,N): a[n]=(g[n]-sum(d*a[d] for d in range(1,n) if n%d==0))/n
    return a
a=plog(W[:200])
print([str(x) for x in a[1:150]])
