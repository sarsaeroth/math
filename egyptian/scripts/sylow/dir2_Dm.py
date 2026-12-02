exec(open("dir2_D3.py").read().split("\nconf=Counter(); bad=[]")[0])
def Dm(n,p,cs,M=6):
    Pp=p**vp(n,p)
    for m in range(1,M+1):
        T=sum(s*(Pp//p**vp(s,p))**m for s in cs)
        if T%n: return False
    return True
for M in [1,2,3,6]:
    conf=Counter(); bad=[]
    for n,i,tr,cs in rows:
        for p,normal,_ in tr:
            d=Dm(n,p,cs,M); conf[(normal,d)]+=1
            if d!=normal: bad.append((n,i,p))
    print(f"D_1..D_{M}: confusion",dict(conf)," false positives:",len(bad))
conf=Counter(); bad=[]
for n,i,tr,cs in rows:
    for p,normal,_ in tr:
        d=Dm(n,p,cs,6) and D3(n,p,cs); conf[(normal,d)]+=1
        if d!=normal: bad.append((n,i,p))
print("D_1..6 + D3:",dict(conf)," false positives:",len(bad),bad[:12])
