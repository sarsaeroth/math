from saddle import *
import family as F, t1
# T1 cases, q-series directly
for k,(A,d) in {'C3T1':(t1.GC3,t1.DC3),'B3T1':(t1.GB3,t1.DB3),'G2T1':(t1.GG2,t1.DG2)}.items():
    c,w=ceff(A,d); f,e=rat(c); print(k,'c_eff(q)=',f,'err',mp.nstr(e,3),'w=',[mp.nstr(t,12) for t in w])
# A1 families: series in p=q^{1/2}, so c_q = 2 c_p
for X in 'CB':
    for r in range(2,9):
        G=F.G_of(X,r); d=[G[i][i] for i in range(r)]
        c,w=ceff(G,d); f,e=rat(2*c)
        cSW = r if X=='C' else mpf(r*(2*r-1))/(r+1)
        print(f'({X}{r},A1) c_eff(q)={f} err={mp.nstr(e,3)}  SunWang c={mp.nstr(cSW,6)}  w={[mp.nstr(t,10) for t in w]}')
