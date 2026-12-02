exec(open('c3a1.py').read().split('# direct')[0])
from prod import prod_exps
SE=ser(); k=0
while k*k<L:
    SE+=mul(mono(k*k),mul(mul(poch(1,2,k,1),poch(2,4,k,1)),inv(poch(2,2,2*k)))); k+=1
SO=ser(); k=0
while k*k+k<L:
    SO+=mul(mono(k*k+k),mul(mul(poch(2,2,k,1),poch(4,4,k,1)),inv(poch(2,2,2*k+1)))); k+=1
print('SE exps',prod_exps(SE,80))
# SO is in Q=p^2
print('SO(Q) exps',prod_exps(SO[::2],80))
