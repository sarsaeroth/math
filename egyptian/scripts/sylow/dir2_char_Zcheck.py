"""Check Proposition Z and Theorem Z (|P| = p^2) on dir2_criterion.txt (orders <= 500).
(i)  p | |Z(G)|  =>  (P normal <=> N_p | |G|)
(ii) P normal and no class size divisible by p^2  =>  p | |Z(G)|
(iii) pairs: no non-normal G shares (|G|, N_p, N_{=p^2}=0) with a normal H unless ... (direct check of the theorem's hypothesis)"""
import re, collections
def vp(n,p):
    k=0
    while n%p==0: n//=p; k+=1
    return k
c=collections.Counter(); prof=collections.defaultdict(set)
for line in open("dir2_criterion.txt"):
    m=re.match(r"(\d+) (\d+) (\[.*\]) (true|false) (\[.*\])",line.strip())
    n,i=int(m.group(1)),int(m.group(2))
    info=eval(m.group(3).replace("true","True").replace("false","False"))
    cs=eval(m.group(5)); z=cs.count(1)
    for p,nor,_ in info:
        if vp(n,p)!=2: continue
        Np=sum(x for x in cs if x%p); N2=sum(x for x in cs if x%(p*p)==0)
        if z%p==0:
            c['i_cases']+=1
            if nor!=(n%Np==0): c['i_FAIL']+=1; print("i fail",n,i,p)
        if nor and N2==0:
            c['ii_cases']+=1
            if z%p: c['ii_FAIL']+=1; print("ii fail",n,i,p)
        if not nor and N2==0 and n%Np==0: c['nonnormal_N2zero_Npdiv']+=1; print("nonnormal, N_{=p^2}=0, N_p | |G|:",n,i,p,z)
print(dict(c))
