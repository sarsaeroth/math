# The |P|=p^2 non-normal cases (orders 501..1000) that pass  N_p | n, v_p(N_p)=2  and test F.
# Which of the older necessary tests (D_m, D3, E, EP) kill them?
exec(open("dir2_EP.py").read().split("\nconf=Counter(); fp=[]")[0])
import re
txt=' '.join(open('dir2_p2big.txt').read().split())
for m in re.finditer(r'\[ (\d+), (\d+) \] .*?cs= ?\[ (.*?) \]',txt):
    n,i=int(m.group(1)),int(m.group(2)); cs=[int(x) for x in m.group(3).split(',')]
    p=2
    print(n,i,"D1",Dm(n,p,cs,1),"D1..3",Dm(n,p,cs,3),"D3",D3(n,p,cs),"E",E(n,p,cs),"EP",EP(n,p,cs))
