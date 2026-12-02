from fractions import Fraction as Fr
import re, ast
def B(x): return x*x-x+Fr(1,6)
def nu(N,a):  # a[g-1], g=1..N, product prod (1-p^n)^{-a_g}
    return -sum(a[g-1]*Fr(N,4)*B(Fr(g,N)) for g in range(1,N+1))
for line in open('bvec2.log'):
    m=re.match(r"(\w) b= (\(.*?\)) E: (\(.*\)) O: (\(.*\))",line.strip())
    X=m.group(1); b=ast.literal_eval(m.group(2)); E=ast.literal_eval(m.group(3)); O=ast.literal_eval(m.group(4))
    tE=E[0]+nu(E[2],E[3]); tO=O[0]+nu(O[2],O[3])
    print(X,b,'E: p^%d*%d'%(E[0],E[1]),'O: p^%d*%d'%(O[0],O[1]),'C_E=',tE,'C_O=',tO,'MODULAR' if tE==tO else 'mismatch', 'C(q-units)=',tE/2)
