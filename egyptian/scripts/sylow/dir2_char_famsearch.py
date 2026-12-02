"""Exact p-adic class profile of G = A x| (C_p^2 x| W), A = sum of coprime irreducible M-modules,
from the data exported by dir2_char_modexp.g.  Searches for non-normal P passing the base test
(N_p | |G|, v_p(N_p) = 2), test M and D1 (Conjecture P2).
usage: python3 dir2_char_famsearch.py p BOUND MAXPARTS"""
import sys, re, itertools
from fractions import Fraction
p=int(sys.argv[1]); BOUND=int(sys.argv[2]); MAXPARTS=int(sys.argv[3]); SKIPW1=len(sys.argv)>4 and sys.argv[4]=="skipW1"
seen=set()
recs=[]
_s=open(f"dir2_char_modexp_{p}.txt").read().replace("rec(","dict(").replace(":=","=").replace("true","True").replace("false","False")
_d=0; _st=0
for _k,_c in enumerate(_s):
    if _c=="(": _d+=1
    elif _c==")":
        _d-=1
        if _d==0: recs.append(eval(_s[_st:_k+1].strip())); _st=_k+1
def vp(n):
    k=0
    while n%p==0: n//=p; k+=1
    return k
def profile(rec,combo):
    # combo: list of (module index, multiplicity)
    mods=rec['mods']; Asz=1
    for i,n in combo: Asz*=mods[i]['q']**(mods[i]['dim']*n)
    N=[0,0,0]
    for ci,(sz,L,Pc) in enumerate(rec['cinfo']):
        CAm=1; CAmP=1; CAml=[1]*(p+1)
        for i,n in combo:
            q=mods[i]['q']; dm,dl,dP=mods[i]['dd'][ci]
            CAm*=q**(n*dm); CAmP*=q**(n*dP)
            for k in range(p+1): CAml[k]*=q**(n*dl[k])
        idx=Asz//CAm
        j2=CAmP if Pc else 0
        ge1=(sum(CAml[k-1] for k in L)+(1-len(L))*CAmP) if L else 0
        N[0]+=sz*idx*j2; N[1]+=sz*idx*(ge1-j2); N[2]+=sz*idx*(CAm-ge1)
    return Asz,N
out=open(f"dir2_char_famsearch_{p}_{BOUND}_{MAXPARTS}{'_skipW1' if SKIPW1 else ''}.txt","w")
tot=0; hits=0
for rec in recs:
    if SKIPW1 and rec['W']==1: continue
    mods=rec['mods']; Msz=sum(c[0] for c in rec['cinfo'])
    sizes=[m['q']**m['dim'] for m in mods]
    order=sorted(range(len(mods)),key=lambda i:sizes[i])
    # enumerate multisets of modules (with repetition) of total size <= BOUND/|M|
    lim=BOUND//Msz
    def rec_enum(start,cur,prod,parts):
        yield cur
        if parts==MAXPARTS: return
        for jj in range(start,len(order)):
            i=order[jj]
            if prod*sizes[i]>lim: break
            yield from rec_enum(jj,cur+[i],prod*sizes[i],parts+1)
    cnt=0
    for ms in rec_enum(0,[],1,0):
        if not any(not mods[i]['trivP'] for i in ms): continue
        combo=[(i,ms.count(i)) for i in sorted(set(ms))]
        Asz,N=profile(rec,combo); n=Asz*Msz
        assert sum(N)==n
        cnt+=1
        if n%N[0]==0 and vp(N[0])==2:
            M= N[1]%N[0]==0 and N[2]%N[0]==0
            D1=Fraction(p*p*N[0]+p*N[1]+N[2],n)
            if (rec['w'],n,tuple(N)) in seen: continue
            seen.add((rec['w'],n,tuple(N))); hits+=1
            out.write(f"W#{rec['w']} |W|={rec['W']} id={rec['idW']} A={[(mods[i]['q'],mods[i]['dim'],n_) for i,n_ in combo]} |G|={n} N={N} s={n//N[0]} M={M} D1={D1}\n")
            if M or D1.denominator==1: out.write("   *** P2/M FAILURE ***\n")
    tot+=cnt
    print(f"W#{rec['w']} |W|={rec['W']} modules={len(mods)} nonnormal groups={cnt}",flush=True)
    out.write(f"W#{rec['w']} done {cnt}\n"); out.flush()
print("total",tot,"base hits",hits)
out.write(f"total {tot} base hits {hits}\n")
