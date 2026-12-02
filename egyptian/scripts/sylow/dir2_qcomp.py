# Analyse dir2_qcomp_*.txt:  Theorem B and test F.
import glob
from collections import Counter
B=Counter(); F=Counter(); Bbad=[]; Fbad=[]; idxq=Counter(); groups=set()
for f in sorted(glob.glob('dir2_qcomp_*_*.txt')):
    for l in open(f):
        t=l.split()
        if len(t)<8: continue
        n,i,p,pa=map(int,t[:4]); nor=t[4]=='true'; qnil=t[5]=='true'; cB,cF=int(t[6]),int(t[7])
        groups.add((n,i))
        if pa==p:   # Theorem B: normal p-complement <=> #{x: p | |x^G|} < n/p
            d = cB < n//p; B[(qnil,d)]+=1
            if d!=qnil: Bbad.append((n,i,p))
        F[(nor, cF<pa)]+=1
        if nor and not cF<pa: Fbad.append((n,i,p))
        # Sylow-p normality when |G:P| is prime q, via Theorem B applied to q
print("groups:",len(groups))
print("Theorem B (|G|_p=p): (p-nilpotent, count<n/p):",dict(B)," failures:",len(Bbad),Bbad[:5])
print("Test F (normal => cntF<|P|): (normal, pass):",dict(F)," violations:",len(Fbad),Fbad[:5])

# Lemma H: N_q > |G|/2  =>  G q-nilpotent.   (N_q = n - cntB)
H=Counter(); Hbad=[]
# |P| = p^2 criterion: P normal <=> N_p | n, v_p(N_p) = 2, cntF < p^2
P2=Counter(); P2bad=[]; P2base=[]
def vp(n,p):
    c=0
    while n%p==0: n//=p; c+=1
    return c
for f in sorted(glob.glob('dir2_qcomp_*_*.txt')):
    for l in open(f):
        t=l.split()
        if len(t)<8: continue
        n,i,p,pa=map(int,t[:4]); nor=t[4]=='true'; qnil=t[5]=='true'; cB,cF=int(t[6]),int(t[7])
        Nq=n-cB
        if 2*Nq>n:
            H[qnil]+=1
            if not qnil: Hbad.append((n,i,p))
        if pa==p*p:
            base = n%Nq==0 and vp(Nq,p)==2
            d = base and cF<pa
            P2[(nor,d)]+=1
            if d!=nor: P2bad.append((n,i,p))
            if base and not nor: P2base.append((n,i,p))
print("Lemma H (N_q>|G|/2 => q-nilpotent): q-nilpotent counts",dict(H)," failures:",Hbad[:5])
print("|P|=p^2 criterion (N_p | n, v_p(N_p)=2, F): (normal, criterion):",dict(P2)," mismatches:",len(P2bad),P2bad[:10])
print("   non-normal passing the base test (N_p | n, v_p(N_p)=2) without F:",len(P2base),P2base[:20])
