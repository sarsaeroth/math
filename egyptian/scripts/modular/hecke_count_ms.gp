\\ tr(T_p | S_k(Gamma0(N))) by modular symbols, N<=25, 5<=p<=61, k=2,4,6. Lines: N k p trace
default(parisizemax,10^9);
{for(N=1,25, forstep(k=2,6,2, M=msinit(N,k,1); S=mscuspidal(M); d=mfdim([N,k],1);
  forprime(p=5,61, if(N%p, print(N," ",k," ",p," ",if(d==0,0,trace(mshecke(M,p,S))))))))}
