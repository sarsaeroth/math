# Direct products A x B vs A' x B' (A,B,A',B' of order <= 500, data dir2_criterion.txt) with equal class-size
# multisets.  The class-size multiset of G is the polynomial M_G = sum_classes prod_q x_q^{v_q(size)} in
# Z[x_2,x_3,...], and M_{AxB} = M_A M_B.  Z[x] is a UFD, so M_A M_B = M_A' M_B' iff the irreducible factor
# multisets agree.  We look for such coincidences that are NOT just {M_A,M_B} = {M_A',M_B'}, and compare
# Sylow normality (P_{AxB} normal iff normal in both factors).
import re, sys
from collections import defaultdict
from sympy import factorint, symbols, factor_list, Poly, primerange, sympify
PR=list(primerange(2,500)); X=symbols(['x%d'%q for q in PR]); XI={q:X[k] for k,q in enumerate(PR)}
def mono(c):
    m=1; q=2
    for q in PR:
        while c%q==0: m*=XI[q]; c//=q
    return m
data={}   # key (n, sizes) -> normal dict
for l in open('dir2_criterion.txt'):
    m=re.match(r'(\d+) (\d+) \[(.*)\] (true|false) \[(.*)\]',l)
    n=int(m.group(1)); cs=tuple(sorted(int(x) for x in m.group(5).split(',')))
    nv={int(a):(b=='true') for a,b in re.findall(r'\[ (\d+), (true|false), \d+ \]',m.group(3))}
    key=(n,cs)
    if key in data and data[key]!=nv: print("MIXED in data",key)
    data.setdefault(key,nv); data.setdefault((key,'id'),(n,int(m.group(2))))
keys=[k for k in data if not (isinstance(k[0],tuple))]
print("distinct class equations",len(keys),flush=True)
sig={}; red=0
for k in keys:
    n,cs=k
    P=sum(mono(c) for c in cs)
    c0,fl=factor_list(P)
    s=[]
    for q,e in factorint(int(c0)).items(): s+=['int%d'%q]*e
    for f,e in fl: s+= [str(Poly(f).as_expr())]*e
    s=tuple(sorted(s)); sig[k]=s
    if len(s)>1: red+=1
print("reducible class polynomials",red,flush=True)
# (integer content is factored into primes 'int<q>' as part of the signature)
# a nontrivial coincidence needs a factor multiset splitting in two different ways.  Enumerate pairs.
bucket=defaultdict(set)
for a in range(len(keys)):
    sa=sig[keys[a]]
    for b in range(a,len(keys)):
        sb=sig[keys[b]]
        if len(sa)+len(sb)<3: continue
        bucket[tuple(sorted(sa+sb))].add((min(a,b),max(a,b)))
def nrm(k,p): return data[k].get(p,True)
hits=0
for U,pairs in bucket.items():
    sigpairs={tuple(sorted((sig[keys[a]],sig[keys[b]]))) for a,b in pairs}
    if len(sigpairs)<2: continue
    hits+=1
    plist=list(pairs)
    primes=set()
    for a,b in plist: primes|=set(data[keys[a]])|set(data[keys[b]])
    vals={(a,b):{p:(nrm(keys[a],p) and nrm(keys[b],p)) for p in primes} for a,b in plist}
    mixed=[p for p in primes if len({v[p] for v in vals.values()})>1]
    tag="MIXED "+str(mixed) if mixed else "same"
    print(tag,[(data[(keys[a],'id')],data[(keys[b],'id')]) for a,b in plist][:6],flush=True)
print("nontrivial product coincidences:",hits)
