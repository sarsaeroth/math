\\ Traces of Hecke operators T_n on S_k(Gamma0(N)) via modular symbols (msinit/mshecke),
\\ independent of the trace formula. Output lines: N k n trace   (n=1 gives dim S_k)
default(parisizemax,10^9);
Tpow(M,S,p,r,N,k) = {
  my(T=TP[p], d=matsize(T)[1], A=matid(d), B=T, C);
  if(r==0, return(A)); if(N%p==0, return(T^r));
  for(i=2,r, C=T*B-p^(k-1)*A; A=B; B=C); B;
}
Tn(M,S,n,N,k,d) = {
  my(f=factor(n), R=matid(d));
  for(i=1,#f~, R=R*Tpow(M,S,f[i,1],f[i,2],N,k)); R;
}
NMAX=50; NN=30;
{
for(N=1,NMAX, forstep(k=2,6,2,
  M=msinit(N,k,1); S=mscuspidal(M);
  d = if(mfdim([N,k],1)==0, 0, matsize(mshecke(M,2,S))[1]);
  if(d!=mfdim([N,k],1), print("DIM MISMATCH ",N," ",k));
  TP=vector(NN); if(d>0, forprime(p=2,NN, TP[p]=mshecke(M,p,S)));
  for(n=1,NN, tr = if(d==0,0, trace(Tn(M,S,n,N,k,d))); print(N," ",k," ",n," ",tr))))
}
