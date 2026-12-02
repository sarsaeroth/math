# Test of the claim: for a coherently orientable pseudomanifold, spec(M) = k - spec(A_dual), and Lew at t<=4.
from common import *
import networkx as nx
def dual(tris,k):
    G=nx.Graph(); G.add_nodes_from(range(len(tris)))
    for i in range(len(tris)):
        for j in range(i):
            if len(set(tris[i])&set(tris[j]))==k-1: G.add_edge(i,j)
    return G
ex={}
ex["octahedron boundary"]=[tuple(sorted((a,b,c))) for a in (0,1) for b in (2,3) for c in (4,5)]
ex["7-vertex torus"]=sorted({tuple(sorted((i%7,(i+1)%7,(i+3)%7))) for i in range(7)}|{tuple(sorted((i%7,(i+2)%7,(i+3)%7))) for i in range(7)})
ex["boundary of 4-simplex (k=4)"]=list(itertools.combinations(range(5),4))
ex["boundary of cross-polytope (k=4)"]=[tuple(sorted((a,b,c,d))) for a in (0,1) for b in (2,3) for c in (4,5) for d in (6,7)]
ex["RP2 6 vertices (non-orientable)"]=[(0,1,2),(0,2,3),(0,3,4),(0,4,5),(0,1,5),(1,2,4),(2,3,5),(1,3,4),(2,4,5),(1,3,5)]
for name,X in ex.items():
    k=len(X[0]); f=len(X)
    ev=spec(X,k); A=nx.to_numpy_array(dual(X,k)); mu=np.sort(k-np.linalg.eigvalsh(A))[::-1]
    lew=max(ev[:t].sum()-f-comb(t,2)-(k-1)*t for t in range(1,f+1))
    print(f"{name}: f={f}, max|spec(M)-(k-spec(A))|={np.abs(ev-mu).max():.2e}, max_t(S_t-Lew)={lew:.3f}")
