# Test F (P normal => every x with |G:P| dividing |x^G| lies in P, so their number is < |P|)
# added to the full chain D1..D3 + D3 + E + EP + index-p^2 Moebius (dir2_E2.py).
exec(open("dir2_E2.py").read().split("\nconf=Counter(); fp=[]; fn=[]\nfor n,i,tr,cs in rows:\n    for p,normal,_ in tr:\n        d=E2ok")[0])
def F(n,p,cs):
    Pp=p**vp(n,p); m=n//Pp
    if m==1: return True   # p-group: nothing to test
    return sum(s for s in cs if s%m==0) < Pp
for name,test in [("F alone",F),("N_p|n and F",lambda n,p,cs: n%sum(s for s in cs if s%p)==0 and F(n,p,cs)),
                  ("D1..D3 and F",lambda n,p,cs: Dm(n,p,cs,3) and F(n,p,cs)),("full chain and F",lambda n,p,cs: F(n,p,cs) and E2ok(n,p,cs))]:
    conf=Counter(); fp=[]
    for n,i,tr,cs in rows:
        for p,normal,_ in tr:
            d=test(n,p,cs); conf[(normal,d)]+=1
            if d and not normal: fp.append((n,i,p))
    print(name, dict(conf), "FP:",len(fp), "FN:",conf[(True,False)], Counter((n,p) for n,_,p in fp).most_common(8))
