import family as F, re, ast, sys, json
sys.path.insert(0,'../nahm_a1'); from prod import prod_exps
from nu import nu
from fractions import Fraction as Fr
L=320; res=[]
for line in open('bvec3.log'):
    m=re.match(r"(\w) b= (\(.*?\))",line); X=m.group(1); b=list(ast.literal_eval(m.group(2)))
    full=F.nahm(X,3,L,b=b)
    halves=[F.nahm(X,3,L,b=b,jfilter=lambda t,e=e:t[0]%2==e) for e in (0,1)]
    assert all(full==halves[0]+halves[1])
    desc=[]
    for h in halves:
        s=list(h); k=next(i for i,v in enumerate(s) if v); s=s[k:]; lead=int(s[0])
        assert all(int(v)%lead==0 for v in s)
        e=prod_exps([int(v)//lead for v in s],len(s)); N=len(e)
        P=next(P for P in range(1,40) if all(e[i]==e[i+P] for i in range(N-P)))
        desc.append(dict(k=k,lead=lead,N=P,a=e[:P],C=str(nu(P,e[:P])-k)))
    res.append(dict(X=X,b_p=b,b_q=[str(Fr(v,2)) for v in b],halves=desc,checked_to_p=L-1))
    print(X,b,[(d['k'],d['lead'],d['N'],d['C']) for d in desc],flush=True)
json.dump(res,open('bvec_closed_forms.json','w'),indent=1)
# equalities between functions
import itertools
S={(r['X'],tuple(r['b_p'])):F.nahm(r['X'],3,200,b=r['b_p']) for r in res}
for (k1,v1),(k2,v2) in itertools.combinations(S.items(),2):
    if k1[0]==k2[0] and all(v1==v2): print('EQUAL',k1,k2)
