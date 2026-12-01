import itertools
V="smtpqw"
E=[("s","m"),("m","t"),("t","s"),("p","s"),("p","m"),("q","m"),("q","t"),("w","t"),("w","s")]
adj=set();[adj.update({(a,b),(b,a)}) for a,b in E]
def D(o,u,v):
    for i,(a,b) in enumerate(E):
        if (a,b)==(u,v): return o[i]
        if (b,a)==(u,v): return not o[i]
    raise
tris=[c for c in itertools.combinations(V,3) if all((x,y) in adj for x,y in itertools.combinations(c,2))]
cyc=[]
for a,b,c in tris: cyc+= [(a,b,c),(a,c,b)]
sc=[]
for t in itertools.permutations(V,4):
    a,b,c,d=t
    if (a,b) in adj and (b,c) in adj and (c,d) in adj and (a,d) in adj and ((a,c) not in adj or (b,d) not in adj):
        sc.append(t)
print(len(tris),len(cyc),len(sc))
hexa="spmqtw"
def circ(o): return sum(1 if D(o,hexa[i],hexa[(i+1)%6]) else -1 for i in range(6))
bad=0;ok=0
for o in itertools.product([False,True],repeat=9):
    if any(D(o,a,b) and D(o,b,c) and D(o,c,a) for a,b,c in cyc): continue
    if any(D(o,a,b) and D(o,b,c) and D(o,c,d) and D(o,a,d) for a,b,c,d in sc): continue
    ok+=1
    if circ(o) not in (2,-2): bad+=1
print(ok,bad)
print(sc)
