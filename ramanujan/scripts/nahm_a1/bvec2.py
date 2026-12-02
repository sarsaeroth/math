import family as F, itertools, sys, numpy as np
sys.path.insert(0,'../nahm_a1'); from prod import prod_exps
def per(a):
    for P in range(1,len(a)//2):
        if all(a[i]==a[i+P] for i in range(len(a)-P)): return P
    return None
def isprod(s):
    nz=[i for i,v in enumerate(s) if v]
    if not nz: return 'zero'
    k=nz[0]; s=s[k:]; lead=int(s[0])
    if not all(int(v)%lead==0 for v in s): return None
    e=prod_exps([int(v)//lead for v in s],len(s)); P=per(e)
    if P is None or P>40: return None
    return (k,lead,P,e[:P])
L=int(sys.argv[1]) if len(sys.argv)>1 else 140
rng=range(-2,6)
for X in 'CB':
    G=F.G_of(X,3)
    for b in itertools.product(rng,repeat=3):
        # need exponent >=0 for all n: check min over small box
        if min(sum(G[i][j]*n[i]*n[j] for i in range(3) for j in range(3))//2+sum(b[i]*n[i] for i in range(3)) for n in itertools.product(range(6),repeat=3))<0: continue
        try:
            E=F.nahm(X,3,L,b=list(b),jfilter=lambda t:t[0]%2==0)
            O=F.nahm(X,3,L,b=list(b),jfilter=lambda t:t[0]%2==1)
        except AssertionError: continue
        pe=isprod(list(E)); po=isprod(list(O))
        if pe and po: print(X,'b=',b,'E:',pe,'O:',po,flush=True)
