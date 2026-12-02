# exact truncated power series in one variable (python ints via numpy object arrays)
import numpy as np
N=150
def setN(n):
    global N; N=n
def zero(): return np.zeros(N,dtype=object)
def one():
    z=zero(); z[0]=1; return z
def mono(e,c=1):
    z=zero()
    if 0<=e<N: z[e]=c
    return z
def mul(a,b): return np.convolve(a,b)[:N]
def shift(a,e):
    z=zero()
    if e<N: z[e:]=a[:N-e]
    return z
def poch(a,d,n=None,sign=-1):
    """(s q^a; q^d)_n with s=-sign... : prod_{i<n} (1 + sign*q^{a+d i}); n=None -> infinity"""
    z=one(); i=0
    while (n is None or i<n):
        e=a+d*i
        if e>=N: break
        z=z+sign*shift(z,e); i+=1
    return z
def ipoch(a,d,n=None,sign=-1):
    """1/prod_{i<n}(1+sign*q^{a+d i})"""
    z=one(); i=0
    while (n is None or i<n):
        e=a+d*i
        if e>=N: break
        for k in range(e,N): z[k]-=sign*z[k-e]
        i+=1
    return z
def inv(f):
    assert f[0]==1
    g=zero(); g[0]=1
    for n in range(1,N): g[n]=-sum(f[k]*g[n-k] for k in range(1,n+1))
    return g
def theta(fe,fs,R=200):
    """sum_{n in Z} fs(n) q^{fe(n)}"""
    z=zero()
    for n in range(-R,R+1):
        e=fe(n)
        if 0<=e<N: z[e]+=fs(n)
    return z
def eq(a,b,upto=None):
    u=N if upto is None else upto
    return all(a[i]==b[i] for i in range(u))
def first_diff(a,b):
    for i in range(N):
        if a[i]!=b[i]: return i
    return None
