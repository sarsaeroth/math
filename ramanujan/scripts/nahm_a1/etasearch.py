"""Find P = E1 + c q^k E2 with E1,E2 eta-quotients (weight w) of level N. P given as int list (q-series), normalized P[0]=1.
Usage: python etasearch.py X r par N"""
import pickle, numpy as np, itertools, sys
X,r,par,N=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
EMAX=int(sys.argv[5]) if len(sys.argv)>5 else 7
TGT=int(sys.argv[6]) if len(sys.argv)>6 else 0
d=pickle.load(open('series_L160.pkl','rb'))
f=d[(X,r)]; P=[int(v) for v in (f if par==2 else f[par::2])]; k0=next(i for i,v in enumerate(P) if v); P=P[k0:]; lead=P[0]
K=110 if par==2 else 70; P=np.array(P[:K],dtype=object)
divs=[m for m in range(1,N+1) if N%m==0]
def etaser(m):
    z=np.zeros(K,dtype=object); z[0]=1
    e=m
    while e<K: z[e:]=z[e:]-z[:K-e].copy(); e+=m
    return z
def inv(a):
    r_=np.zeros(K,dtype=object); r_[0]=1
    for n in range(1,K): r_[n]=-sum(a[j]*r_[n-j] for j in range(1,n+1))
    return r_
# log-series: log (q^m;q^m) coefficients -> use exponent vectors: series of prod (q^m)^e via exp of sum e*log
# simpler: precompute powers via repeated multiplication with int arrays (object)
base={m:etaser(m) for m in divs}; ibase={m:inv(base[m]) for m in divs}
pw={}
def power(m,e):
    if (m,e) not in pw:
        z=np.zeros(K,dtype=object); z[0]=1
        b=base[m] if e>0 else ibase[m]
        for _ in range(abs(e)): z=np.convolve(z,b)[:K]
        pw[(m,e)]=z
    return pw[(m,e)]
sys.path.insert(0,'../nahm_a1'); from prod import prod_exps
def per(a):
    for Pp in range(1,len(a)//2):
        if all(a[i]==a[i+Pp] for i in range(len(a)-Pp)): return Pp
    return None
w2=0  # weight constraint: sum e = 0 for weight 0 product (P itself is weight-0 product sum)
found=0
for es in itertools.product(range(-EMAX,EMAX+1),repeat=len(divs)-1):
    # weight 0: last exponent fixed
    el=-sum(es); 
    if abs(el)>EMAX: continue
    e=list(es)+[el]
    # order at infinity: sum d e_d == 0 (same q^C as P's leading term after normalization) -> E1 starts like P with matching q-power
    if sum(m*x for m,x in zip(divs,e))!=TGT: continue
    z=np.zeros(K,dtype=object); z[0]=1
    for m,x in zip(divs,e):
        if x: z=np.convolve(z,power(m,x))[:K]
    R=P//1 - lead*z if False else P - lead*z
    nz=[i for i in range(K) if R[i]!=0]
    if not nz: print('single product',e); continue
    k=nz[0]; c=R[k]
    if k<1: continue
    Rr=R[k:]
    if not all(int(v)%int(c)==0 for v in Rr): continue
    ex=prod_exps([int(v)//int(c) for v in Rr],len(Rr))
    pp=per(ex)
    if pp and pp<=2*N and len(ex)>=3*pp:
        print('FOUND E1 exps',dict(zip(divs,e)),'k',k,'c',c,'lead',lead,'E2 per',pp,ex[:pp],flush=True); found+=1
print('done',found)
