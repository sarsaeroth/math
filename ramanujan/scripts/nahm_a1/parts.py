import pickle, numpy as np, sys
sys.path.insert(0,'../nahm_a1'); from prod import prod_exps
d=pickle.load(open('series_L160.pkl','rb'))
def per(a):
    for P in range(1,len(a)//2):
        if all(a[i]==a[i+P] for i in range(len(a)-P)): return P
    return None
for (X,r),f in sorted(d.items()):
    for par in (0,1):
        part=list(f[par::2]); k=next(i for i,v in enumerate(part) if v); part=part[k:]; lead=int(part[0])
        if not all(int(v)%lead==0 for v in part): print(X,r,par,'nondiv'); continue
        e=prod_exps([int(v)//lead for v in part],len(part))
        print(X,r,'par',par,'lead',lead,'period',per(e),e[:24])
