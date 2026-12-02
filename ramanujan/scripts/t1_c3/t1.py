import numpy as np, itertools, sys
sys.path.insert(0,'../nahm_a1'); import family as F
def nahm_q(G,dd,L,b=None,R=None):
    """sum q^{1/2 n^T G n + b.n}/prod (q^{d_i};q^{d_i})_{n_i}; G even diagonal assumed so exponent integer"""
    r=len(dd); b=b or [0]*r; out=np.zeros(L,dtype=object); R=R or int(3*np.sqrt(2*L))+6; cache={}
    for n in itertools.product(range(R),repeat=r):
        e2=sum(G[i][j]*n[i]*n[j] for i in range(r) for j in range(r)); 
        e=e2//2+sum(b[i]*n[i] for i in range(r))
        if e>=L or e<0: continue
        t=np.zeros(L-e,dtype=object); t[0]=1
        for i in range(r):
            if n[i]:
                k=(dd[i],n[i])
                if k not in cache: cache[k]=F.inv_poch(L,dd[i],n[i])
                t=np.convolve(t,cache[k][:L-e])[:L-e]
        out[e:]+=t
    return out
GC3=[[2,-1,0],[-1,2,-2],[0,-2,4]]; DC3=[1,1,2]
GB3=[[4,-2,0],[-2,4,-2],[0,-2,2]]; DB3=[2,2,1]
GG2=[[2,-3],[-3,6]]; DG2=[1,3]
if __name__=='__main__':
    L=40
    print('C3T1',list(nahm_q(GC3,DC3,L,R=30)))
    print('B3T1',list(nahm_q(GB3,DB3,L,R=30)))
    print('G2T1',list(nahm_q(GG2,DG2,L,R=40)))
