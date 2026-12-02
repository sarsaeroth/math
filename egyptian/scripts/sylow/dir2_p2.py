# |P| = p^2: which fraction-readable tests decide Sylow normality (orders <= 500 data)?
exec(open("dir2_E2.py").read().split("\nconf=Counter(); fp=[]; fn=[]\nfor n,i,tr,cs in rows:\n    for p,normal,_ in tr:\n        d=E2ok")[0])
def F(n,p,cs):
    Pp=p**vp(n,p); m=n//Pp
    if m==1: return True   # p-group: nothing to test
    return sum(s for s in cs if s%m==0) < Pp
def Np(n,p,cs): return sum(s for s in cs if s%p)
def base(n,p,cs):  # N_p | n and (N_p)_p = |P| (P abelian)
    N=Np(n,p,cs); return n%N==0 and vp(N,p)==vp(n,p)
tests=[("base",base),("D1",lambda n,p,cs:Dm(n,p,cs,1)),("D1..3",lambda n,p,cs:Dm(n,p,cs,3)),("F",F),
       ("base+F",lambda n,p,cs:base(n,p,cs) and F(n,p,cs)),("D1+F",lambda n,p,cs:Dm(n,p,cs,1) and F(n,p,cs)),
       ("D1..3+F",lambda n,p,cs:Dm(n,p,cs,3) and F(n,p,cs)),("EP",EP),("EP+F",lambda n,p,cs:EP(n,p,cs) and F(n,p,cs))]
for name,t in tests:
    conf=Counter(); fp=[]
    for n,i,tr,cs in rows:
        for p,normal,_ in tr:
            if vp(n,p)!=2: continue
            d=t(n,p,cs); conf[(normal,d)]+=1
            if d and not normal: fp.append((n,i,p))
    print(name,dict(conf),"FP",len(fp),"FN",conf[(True,False)],fp[:12],flush=True)
