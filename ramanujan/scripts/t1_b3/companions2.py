# W_{a,b}(p) = sum p^{k^2+2j^2+a k+b j} (-x;x)_{k+j}/((x^2;x^2)_k(x^2;x^2)_j)
# b=(t,-t,b3) (t even) corresponds to (a,b) = (2 b3 - t, 2 b3) and theta sum_{n = k + t/2 mod 2} p^{n^2}
from verify import Wser, mul, eta
L=160
for (a,b) in [(-2,0),(2,0),(0,2),(4,2),(-4,0),(4,0),(-2,2),(6,2)]:
    W=Wser(L+10,a,b) if a>=0 else None
    if a<0:
        # shift: negative powers possible; compute with offset
        import verify
        off=10
        W=[0]*(L+off)
        # recompute manually with offset
        K=int((L+off)**0.5)+3
        mq=[[1]+[0]*(L+off-1)]
        for n in range(1,2*K+2):
            s=mq[-1][:]; verify.poch_step(s,2*n,-1,L+off); mq.append(s)
        iq=[[1]+[0]*(L+off-1)]
        for n in range(1,K+2):
            s=iq[-1][:]; verify.invpoch_step(s,4*n,L+off); iq.append(s)
        for k in range(K+1):
            for j in range(K+1):
                e=k*k+2*j*j+a*k+b*j+off
                if e>=L+off: continue
                assert e>=0
                t=mul(mul(iq[k],iq[j],L+off-e),mq[k+j],L+off-e)
                for i,c in enumerate(t): W[e+i]+=c
    s=mul(mul(mul(W,eta(1,1,len(W)),len(W)),eta(2,-1,len(W)),len(W)),eta(4,1,len(W)),len(W))
    nz=[(i-(10 if a<0 else 0),c) for i,c in enumerate(s[:130]) if c]
    print((a,b),len(nz),nz[:24])
