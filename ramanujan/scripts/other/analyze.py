import numpy as np, glob, mpmath as mp
def lhs_target(x,th):
    s=0.0; n=1
    while n<=x:
        y=x/n; Fv = y-0.5 if abs(y-round(y))<1e-12 else np.floor(y)
        s+=Fv*np.cos(2*np.pi*n*th); n+=1
    return s-0.25+x*np.log(2*np.sin(np.pi*th))
for x,th,tag in [(2.5,0.3,'2.5_0.3'),(3.0,0.2,'3_0.2')]:
    S=np.concatenate([np.load('S_%s_%d_%d.npy'%(tag,b*1000+1,(b+1)*1000+1)) for b in range(6)])
    P=np.sqrt(x)/2*np.cumsum(S); T=lhs_target(x,th)
    M=len(S); m=np.arange(1,M+1)
    print('x=%g th=%g  target %.9f'%(x,th,T))
    # decay of S_m
    for a,b in [(100,200),(1000,2000),(4000,6000)]:
        print('  |S_m| rms m in [%d,%d): %.3e'%(a,b,np.sqrt(np.mean(S[a-1:b-1]**2))))
    for k in (100,1000,3000,6000): print('  partial m<=%d: %.9f'%(k,P[k-1]))
    # Cesaro / Riesz means of partial sums over tail windows
    for a in (1000,3000):
        print('  mean of partials m in [%d,6000]: %.9f   (dev from target %.2e)'%(a,P[a-1:].mean(),P[a-1:].mean()-T))
    # second-order Cesaro of partials
    C1=np.cumsum(P)/m; C2=np.cumsum(C1)/m
    print('  C1(6000)=%.9f C2(6000)=%.9f'%(C1[-1],C2[-1]))
    print('  max |partial - target| for m>=3000: %.2e'%np.max(np.abs(P[2999:]-T)))
