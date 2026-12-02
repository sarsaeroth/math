import sys, pickle, json
import os
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.environ.get("CERT_DATA", HERE)
sys.set_int_max_str_digits(0)
sys.path.insert(0, HERE)
from emitB import mask, lt_tree, OUT
from emit import build, toL, sub
name=sys.argv[1]; CAP=6000
d=pickle.load(open(f'{name}.pkl','rb')); levels=d['levels']; fmax=max(d['targets'])
M=f'CertM{name}'
hdr=lambda imp: imp+'\nset_option Elab.async false\nset_option maxHeartbeats 0\n\nnamespace Simplicial.Cert.'+M+'\n\nopen Simplicial.Cert\n'
mods=[]; main=[]; imps=''
for f in range(1,fmax+1):
    ml=[sorted(mask(F) for F in Z) for Z in levels[f]]
    T=build(list(enumerate(ml)))
    if len(ml)<=CAP:
        main.append(f'def T{f} : BM := {lt_tree(T)}\n'); continue
    s=0
    while len(ml) > CAP*(1<<s): s+=1
    for c in range(1<<s):
        st=sub(T,s,c)
        mod=f'{M}T{f}_{c}'
        open(f'{OUT}/{mod}.lean','w').write(hdr('import MathFormal.Simplicial.CertBits\n')+f'def T{f}_p{c} : BM := {lt_tree(st)}\n\nend Simplicial.Cert.{M}\n')
        mods.append(mod); imps+=f'import MathFormal.Simplicial.{mod}\n'
    def asm(depth,c,node):
        if depth==s: return f'T{f}_p{c}'
        assert node[0]=='nd'
        return f'(.nd {asm(depth+1,c,node[1])} {asm(depth+1,c+(1<<depth),node[2])})'
    main.append(f'def T{f} : BM := {asm(0,0,T)}\n')
open(f'{OUT}/{M}T.lean','w').write(hdr('import MathFormal.Simplicial.CertBits\n'+imps)+'\n'.join(main)+f'\nend Simplicial.Cert.{M}\n')
j=json.load(open(f'{name}.emitB.json'))
ml_=j['modules']; i=ml_.index(f'{M}T')
j['modules']=ml_[:i]+mods+ml_[i:]
json.dump(j,open(f'{name}.emitB.json','w'))
print(mods)
