# |P| = p^2: candidate criteria on dir2_p2data.txt (orders <= 1000, non-prime-power, except 768).
from collections import Counter
def vp(n,p):
    c=0
    while n%p==0: n//=p; c+=1
    return c
R=[]
for l in open('dir2_p2data.txt'):
    t=l.split()
    if len(t)<10: continue
    n,i,p=map(int,t[:3]); nor=t[3]=='true'; Np,N1,N2,cF,cFZ,z=map(int,t[4:10])
    R.append((n,i,p,nor,Np,N1,N2,cF,cFZ,z))
def base(n,p,Np): return n%Np==0 and vp(Np,p)==2
def D1(n,p,Np,N1,N2): return (p*p*Np+p*N1+N2)%n==0          # sum_i 1/|C(x_i)|_{p'} is an integer
def F(n,p,cF): return cF<p*p
def FZ(n,p,cFZ,z): return cFZ<=p*p*(z//p**vp(z,p))
tests={"base":lambda r:base(r[0],r[2],r[4]),
       "D1":lambda r:D1(r[0],r[2],r[4],r[5],r[6]),
       "base+F":lambda r:base(r[0],r[2],r[4]) and F(r[0],r[2],r[7]),
       "base+FZ":lambda r:base(r[0],r[2],r[4]) and FZ(r[0],r[2],r[8],r[9]),
       "base+D1":lambda r:base(r[0],r[2],r[4]) and D1(r[0],r[2],r[4],r[5],r[6]),
       "base+D1+FZ":lambda r:base(r[0],r[2],r[4]) and D1(r[0],r[2],r[4],r[5],r[6]) and FZ(r[0],r[2],r[8],r[9]),
       "key (n,p,N_p,N_=p) mixed":None}
print("cases:",len(R),"normal:",sum(r[3] for r in R))
for name,t in tests.items():
    if t is None: continue
    conf=Counter(); fp=[]; fn=[]
    for r in R:
        d=t(r); conf[(r[3],d)]+=1
        if d and not r[3]: fp.append(r[:3])
        if r[3] and not d: fn.append(r[:3])
    print(f"{name:12s}",dict(conf),"FP",len(fp),fp[:12],"FN",len(fn),fn[:5])
from collections import defaultdict
K=defaultdict(set); ex=defaultdict(list)
for r in R: K[(r[0],r[2],r[4],r[5])].add(r[3]); ex[(r[0],r[2],r[4],r[5])].append(r[1])
mixed=[(k,ex[k][:8]) for k in K if len(K[k])>1]
print("p-adic key (n,p,N_p,N_=p): keys",len(K),"mixed",len(mixed),mixed[:10])
