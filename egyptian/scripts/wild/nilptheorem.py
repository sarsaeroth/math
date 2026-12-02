import re, sys
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tame'))
import io; _o=sys.stdout; sys.stdout=io.StringIO()
from tame_structure import tame_r
sys.stdout=sys.__stdout__
from fractions import Fraction
from collections import Counter, defaultdict
from sympy import factorint
def qpart(x,q):
    r=1
    while x%q==0: x//=q; r*=q
    return r
def ordm(r,t):
    if t==1: return 1
    x=r%t; k=1
    while x!=1: x=x*r%t; k+=1
    return k
def factor_q(cents, q):
    s=sum(Fraction(1,qpart(c,q)) for c in cents)        # = k/k_q
    cnt=Counter(qpart(c,q) for c in cents)
    m=int(s); assert s==m and all(v%m==0 for v in cnt.values())
    return tuple(sorted(sum(([c]*(v//m) for c,v in cnt.items()),[])))
def ispow(x,q):
    while x%q==0: x//=q
    return x==1
def tame_ok(Fq, q, p):
    nq=max(Fq); a_tot=0; x=nq
    while x>1: x//=q; a_tot+=1
    for alpha in range(a_tot+1):
        d=ordm(p,q**alpha)
        if not ispow(d,q): continue
        beta=a_tot-alpha
        if q**beta % d: continue
        if tuple(tame_r(p, q**alpha, q**beta)) == Fq: return True
    return False
def predict(n, sizes, p):
    cents=[n//s for s in sizes]
    for q in factorint(n):
        if q==p: continue
        if not tame_ok(factor_q(cents,q), q, p): return False
    return True
fib=defaultdict(list)
txt=open('tamequot.txt').read().replace('\\\n','')
for l in txt.splitlines():
    m=re.match(r'(\d+) (\d+) (\w+) \[ (.*?) \] \[ (.*) \]',l.strip())
    if not m: continue
    n=int(m.group(1)); nil=m.group(3)=='true'
    tq=[x.strip()=='true' for x in m.group(4).split(',')]
    ce=tuple(int(x) for x in m.group(5).split(','))
    fib[(n,ce)].append((nil,tq))
ok=bad=0; badlist=[]
for (n,ce),v in fib.items():
    if not all(nil for nil,_ in v): continue
    for idx,p in enumerate([2,3,5,7]):
        actual=any(tq[idx] for _,tq in v)
        pred=predict(n,ce,p)
        if actual==pred: ok+=1
        else: bad+=1; badlist.append((n,p,actual,pred))
print("nilpotent fibers x p: agree",ok,"disagree",bad, badlist[:10])
