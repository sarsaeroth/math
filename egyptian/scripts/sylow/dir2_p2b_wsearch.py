# Conjecture P2 / test M in the family G = A x| P, P = C_p^2, A abelian p'-group (t = 1, p-nilpotent).
# Write A = F x prod_l W_l (l over the p+1 lines of P; W_l = part on which P acts with kernel exactly l).
# With w_l = |W_l| (w_l = 1 or a product of q^e with ord_p(q) | e) all p-adic counts are explicit:
#   N_p/|A|      = 1/W + (p-1) sum 1/w_l,                W = prod w_l
#   N_{=p}/|A|   = sum (w_l-1)/W + (p-1) sum (1 - 1/w_l)
#   N_{=p^2}/|A| = 1 - (sum w_l - p)/W
# Tests: base (s = |G|/N_p integer prime to p), D1 (integral), M (N_p | N_{=p}).
# Also "match": (s, N_{=p}/N_p, N_{=p^2}/N_p) equals (|T|, #refl(T), #fpf(T)) for some p'-subgroup T of Aut(C_p^2).
from fractions import Fraction as Fr
from itertools import combinations_with_replacement as cwr
import sys
from sympy import factorint, n_order
p=int(sys.argv[1]); B=int(sys.argv[2])
def realizable(w):
    if w==1: return True
    if w%p==0: return False
    return all(e % n_order(q,p)==0 for q,e in factorint(w).items())
R=[w for w in range(1,B+1) if realizable(w)]
print("p",p,"bound",B,"#values",len(R))
cnt=dict(base=0,D1=0,M=0,baseD1=0,baseM=0); ex=[]
for ws in cwr(R,p+1):
    if sum(1 for w in ws if w>1)<2: continue   # m>=2 (m=1 is a direct product with C_p, handled by the prime-order theorem)
    W=1
    for w in ws: W*=w
    s0=Fr(1,W)+(p-1)*sum(Fr(1,w) for w in ws)
    s1=sum(Fr(w-1,W) for w in ws)+(p-1)*sum(1-Fr(1,w) for w in ws)
    s2=1-Fr(sum(ws)-p,W)
    assert s0+s1+s2==p*p
    s=Fr(p*p)/s0
    base= s.denominator==1 and s.numerator%p!=0
    D1=1+((p*p-1)*s0+(p-1)*s1)/(p*p)
    d1= D1.denominator==1
    M= s.denominator==1 and (s1/s0).denominator==1
    cnt['base']+=base; cnt['D1']+=d1; cnt['M']+=M; cnt['baseD1']+=base and d1; cnt['baseM']+=base and M
    if (base and d1) or M: ex.append((ws,s,s1/s0,s2/s0,D1))
print(cnt); print(ex[:20])
