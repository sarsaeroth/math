# Task 1, identification: compare the Durfee pieces U_b, V_b (from work/P/c3new.pkl, offset 20) with closed forms.
import pickle, qs
from qs import *
qs.N=140
d=pickle.load(open('../t1_c3/c3new.pkl','rb'))
OFF=20
def ser(g): return np.array([g[i+OFF] for i in range(140)],dtype=object)
pre_U=mul(poch(1,2,sign=+1),ipoch(2,2))          # (-q;q^2)/(q^2;q^2)
pre_V=mul(poch(2,2,sign=+1),ipoch(2,2))          # (-q^2;q^2)/(q^2;q^2)
def Th(a,p=1,neg=False):
    # Theta_a(p^.) = sum (-1)^n P^{(9n^2-(9-2a)n)/2}, P = q^p or P=-q
    if neg: return theta(lambda n:(9*n*n-(9-2*a)*n)//2, lambda n:(-1)**(n+(9*n*n-(9-2*a)*n)//2))
    return theta(lambda n:p*(9*n*n-(9-2*a)*n)//2, lambda n:(-1)**n)
cl={(-1,1,0):(shift(mul(pre_U,Th(2,4)),1), mul(pre_V,Th(4,neg=True))),
    (1,-1,2):(shift(mul(pre_U,Th(1,4)),2), mul(pre_V,Th(2,neg=True)))}
for b,(U,V) in d.items():
    U=ser(U); V=ser(V)
    print(b,'U match to q^139:',eq(U,cl[b][0]),' V match:',eq(V,cl[b][1]), ' V sign-normalised lead',cl[b][1][0])
# product forms of Theta_a(q^4) : (q^{4a},q^{36-4a},q^36;q^36)
for a in (1,2):
    pr=mul(mul(poch(4*a,36),poch(36-4*a,36)),poch(36,36))
    print('Theta_%d(q^4) product ok'%a, eq(pr,Th(a,4)))
