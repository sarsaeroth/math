from fractions import Fraction as F
from itertools import combinations
from sympy import primerange, factorint, prime
J=[6,21,34,46,58,77,87,115,155,215,287,391,10,22,35,51,62,82,91,119,187,221,299,689,14,26,38,55,65,85,93,123,203,247,319,731,15,33,39,57,69,86,95,133,209,265,323,901]
print("Johnson sum", sum(F(1,d) for d in J), all(len(factorint(d))==2 and max(factorint(d).values())==1 for d in J), len(set(J)))
S=[30,42,66,70,78,105,110,154,165,195,273,286]
print("1/7 rep", sum(F(1,d) for d in S))
def block(n,k):
    ps=list(primerange(2,prime(n)+1)); items=[1]*0
    from math import prod
    items=[prod(c) for c in combinations(ps,k)]
    s=sum(items); b=1
    for x in items: b|=b<<x
    bits=bin(b)[2:][::-1]
    # find longest run of 1s containing s//2
    m=s//2; lo=m
    while bits[lo-1]=='1': lo-=1
    hi=m
    while bits[hi+1]=='1': hi+=1
    return s,lo,hi
for n,k in [(8,4),(8,5),(8,6)]: print("L",n,k,block(n,k))
# a(k): largest not sum of distinct squarefree omega=k numbers
from math import prod
def a(k,LIM):
    ps=list(primerange(2,LIM)); items=[]
    def rec(start,cur,depth):
        if depth==k: items.append(cur); return
        for i in range(start,len(ps)):
            if cur*ps[i]**(k-depth)>LIM: break
            rec(i+1,cur*ps[i],depth+1)
    rec(0,1,0)
    b=1;mask=(1<<(LIM+1))-1
    for x in sorted(items): b=(b|(b<<x))&mask
    bits=bin(b)[2:][::-1].ljust(LIM+1,'0')
    last=max(i for i in range(LIM//2) if bits[i]=='0')
    return last
for k,L in [(1,200),(2,2000),(3,20000),(4,200000),(5,3000000)]: print("a",k,a(k,L))
