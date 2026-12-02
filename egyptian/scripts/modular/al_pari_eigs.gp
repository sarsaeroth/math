\\ Atkin-Lehner eigenvalues of weight-2 newforms on Gamma0(L), per Galois orbit.
\\ Usage: LMIN=1 LMAX=1000 STEP=3 OFF=0 gp -q al_pari_eigs.gp  (params from environment)
default(parisizemax,1500000000); default(nbthreads,1);
LMAX=eval(getenv("LMAX")); STEP=eval(getenv("STEP")); OFF=eval(getenv("OFF")); LMIN=eval(getenv("LMIN"));
{forstep(L=LMIN+OFF,LMAX,STEP,
  mf=mfinit([L,2],0);
  if(mfdim(mf)==0, print(L," []"); next);
  f=factor(L);
  E=vector(#f~,i,mfatkineigenvalues(mf,f[i,1]^f[i,2]));
  no=#E[1];
  out=vector(no,j,[#E[1][j], vector(#f~,i,E[i][j][1])]);
  print(L," ",out));}
