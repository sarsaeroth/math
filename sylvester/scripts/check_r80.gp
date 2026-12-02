\\ check_r80.gp -- exact checks for rounds 79-80 (Silverman's Problem 225 at prime exponents,
\\ rough Mersenne numbers, witness ranges, the T-criterion, quantitative-Subspace data, BFKS exponents).
\\ Each block states its claims first and prints "N failures".  Exact integer/rational arithmetic
\\ unless a line says "floating point".  Run: gp -q -s 256000000 check_r80.gp < /dev/null
\\ Notation: G(n) = gcd(2^n-1,3^n-1), M_p = 2^p-1, q_p = (3^p-1)/2,
\\ V = 3/(log 2 log 3), c_M = 2/sqrt(V) (Lemma M constant).
default(realprecision, 50); default(parisizemax, 800000000);
G(n) = gcd(2^n-1, 3^n-1);
okm(m) = (m%24==0) || (m%4==2 && m%3);   \\ admissible witness index m=(l-1)/p
V = 3/(log(2)*log(3)); cM = 2/sqrt(V);
TOT = 0;
fm(m) = if(m%24==0, 1, if(m%4==2 && m%3, 1/2, 0));
Sg(m) = my(fa=factor(m)[,1], s=2*C2); for(i=1,#fa, if(fa[i]>2, s*=(fa[i]-1)/(fa[i]-2))); s;
w(m) = 4*fm(m)*Sg(m)/m^2;
eps(t) = 2^((t%8==0)+(t%12==0));
ck(k,t,e) = ((2+2*t)*k+e+1/84-1-4*t)/(2*k-1);
slope(kap) = deriv((1+kap*('x-5/2))/'x);

\\ ---------------------------------------------------------------------------------------------
\\ Block 1 (Silverman data, p <= 2*10^4).  Claims:
\\  (a) #{5<=p<=20000 : G(p)>1} = 184, and 162 of these are p = 11 mod 12 with 2p+1 prime;
\\  (b) every prime l | G(p) has l = 1 mod 2p, l = +-1 mod 24, and (l-1)/p admissible (Lemma 2.1);
\\  (c) Prop D: sum_{p<=y} log G(p) <= (log 6/2)(2s+1)s(s+1), s = floor(sqrt y), at y = 1000,3000,6000,20000;
\\  (d) Pi-criterion data: sum_{p<=D} log G(p) / sum_{5<=p<=D} log p = 0.1431, 0.1206, 0.1142 at
\\      D = 1000, 3000, 6000, with 21, 46, 80 bad primes (floating point for the ratios).
{
my(t0=getabstime(), f=0, nb=0, nsg=0, S=0., th=0., marks=[1000,3000,6000,20000], j=1, nbad=0);
forprime(p=5, 20000,
  my(g=G(p)); th += log(p);
  if(g>1, nb++; S += log(g);
    if(p%12==11 && isprime(2*p+1), nsg++);
    my(fa=factor(g)[,1]);
    for(i=1,#fa, my(l=fa[i]);
      if((l-1)%(2*p) || !(l%24==1 || l%24==23) || !okm((l-1)/p), f++; print("  congruence failure p=",p," l=",l))));
  if(p >= marks[j] || nextprime(p+1) > marks[j],
    my(y=marks[j], s=sqrtint(y), bnd=log(6)/2*(2*s+1)*s*(s+1));
    if(S > bnd, f++);
    printf("  y=%6d: sum log G(p)=%9.3f  ratio to sum_{5<=p<=y} log p =%.4f  bad=%d of %d  PropD bound=%.1f\n",
           y, S, S/th, nb, primepi(y)-2, bnd);
    if(y==1000 && (nb!=21 || abs(S/th-0.1431)>0.0001), f++);
    if(y==3000 && (nb!=46 || abs(S/th-0.1206)>0.0001), f++);
    if(y==6000 && (nb!=80 || abs(S/th-0.1142)>0.0001), f++);
    j++; if(j>#marks, break)));
print("  bad p <= 20000: ", nb, " (claim 184);  of which p=11 mod 12 with 2p+1 prime: ", nsg, " (claim 162)");
if(nb!=184, f++); if(nsg!=162, f++);
print("Block 1: ", f, " failures   [", (getabstime()-t0)\1000, " s]"); TOT += f;
}

\\ ---------------------------------------------------------------------------------------------
\\ Block 2 (Sophie Germain forcing, p <= 2*10^5).  Claims:
\\  (a) p = 11 mod 12 and 2p+1 prime  ==>  2^p = 3^p = 1 mod 2p+1 (so G(p) > 1): 0 violations;
\\  (b) there are 1041 such p in [5, 2*10^5] (all bad; the project log counts 1165 bad p in this range);
\\  (c) p = 5 mod 12 (or p = 1, 7 mod 12) with 2p+1 prime never has 2p+1 | G(p) (2p+1 = 11, 3, 15 mod 24);
\\  (d) heuristic constant A = sum_{m even} w(m) = 0.76891 (partial sum m <= 10^6, floating point), w(2)/A = 0.8586.
{
my(t0=getabstime(), f=0, n=0, v=0, v2=0);
forprime(p=5, 200000, if(isprime(2*p+1),
  my(l=2*p+1, b=(Mod(2,l)^p==1 && Mod(3,l)^p==1));
  if(p%12==11, n++; if(!b, v++), if(b, v2++))));
print("  SG primes p=11 mod 12 up to 2e5: ", n, " (claim 1041); violations of forcing: ", v, "; other classes with 2p+1 | G(p): ", v2);
if(n!=1041, f++); f += v + v2;
C2 = prodeulerrat(1-1/(q-1)^2, 1, 3);
my(A = sum(k=1, 500000, w(2*k)));
printf("  C2 = %.8f   A (m<=10^6) = %.6f   w(2)/A = %.4f   [floating point]\n", C2, A, w(2)/A);
if(abs(A-0.768915)>2e-6 || abs(w(2)/A-0.8586)>1e-4, f++);
print("Block 2: ", f, " failures   [", (getabstime()-t0)\1000, " s]"); TOT += f;
}

\\ ---------------------------------------------------------------------------------------------
\\ Block 3 (Lemma M).  Claims: c_M = 2/sqrt(V) = 2 sqrt(log2 log3/3) = 1.00763...;
\\  every prime l | G(p), 5 <= p <= 10^4, has log l < c_M sqrt(p); the maximum of log l/sqrt(p) is printed.
\\  Also: every nonzero e in Lambda_l (l | G(p)) found by the proof has h(e) <= 2 sqrt(p/V) (checked by
\\  exhibiting such e for p <= 2000 via an exhaustive search of the Minkowski region).
{
my(t0=getabstime(), f=0, mx=0., arg=0);
printf("  V = %.10f   c_M = 2/sqrt(V) = %.10f\n", V, cM);
forprime(p=5, 10000, my(g=G(p)); if(g>1,
  my(fa=factor(g)[,1]); for(i=1,#fa, my(r=log(fa[i])/sqrt(p)); if(r>mx, mx=r; arg=[p,fa[i]]); if(r>=cM, f++))));
printf("  max log(l)/sqrt(p) over l | G(p), p <= 10^4: %.4f at p=%d (bound %.5f)\n", mx, arg[1], cM);
\\ the maximum is attained at small p only: over 100 <= p <= 2*10^4 it is 0.4868 (p=131, l=263),
\\ over 1000 <= p <= 2*10^4 it is 0.2463 (p=1931, l=50207)
foreach([100,1000], lo, my(m2=0., a2=0); forprime(p=lo, 20000, my(g=G(p)); if(g>1,
  my(fa=factor(g)[,1]); for(i=1,#fa, my(r=log(fa[i])/sqrt(p)); if(r>m2, m2=r; a2=[p,fa[i]]))));
  printf("  max over %d <= p <= 20000: %.4f at (p,l)=%s\n", lo, m2, a2);
  if((lo==100 && (abs(m2-0.4868)>1e-4 || a2!=[131,263])) || (lo==1000 && (abs(m2-0.2463)>1e-4 || a2!=[1931,50207])), f++));
\\ explicit short vectors: for l | G(p), p <= 2000, find e != 0 with 2^e1 3^e2 = 1 mod l and h(e) <= 2 sqrt(p/V)
my(nv=0);
forprime(p=5, 2000, my(g=G(p)); if(g>1, my(fa=factor(g)[,1]); for(i=1,#fa, my(l=fa[i], R=2*sqrt(p/V), ok=0,
   B=floor(R/log(2)));
   for(a=-B, B, if(ok, break); for(b=0, floor(R/log(3)), if((a||b) && (b>0 || a>0),
       my(h=if(a>=0, a*log(2)+b*log(3), max(-a*log(2), b*log(3))));
       if(h<=R && Mod(2,l)^a*Mod(3,l)^b==1, ok=1; break))));
   nv++; if(!ok, f++; print("  no short vector for p=",p," l=",l)))));
print("  short vectors exhibited for ", nv, " witness primes (p <= 2000)");
print("Block 3: ", f, " failures   [", (getabstime()-t0)\1000, " s]"); TOT += f;
}

\\ ---------------------------------------------------------------------------------------------
\\ Block 4 (Theorem B3 and E_24 on [5,400]).  E = {p : every prime factor l of M_p has log l >= c_M sqrt p};
\\  E_24 = {p : no prime factor l < exp(c_M sqrt p) of M_p is = +-1 mod 24}.  Claims:
\\  (a) #(E cap [5,400]) = 37, #(E cap (100,400]) = 22, and G(p) = 1 for every p in E cap [5,400];
\\  (b) E subset of E_24, and G(p) = 1 for every p in E_24 cap [5,400] (count printed);
\\  (c) the Mersenne prime exponents 5 <= p <= 400 lie in E.
\\  Exact: the prime factors l <= Z_p = floor(exp(c_M sqrt p)) of M_p are enumerated as l = 2kp+1,
\\  l = +-1 mod 8 (necessary), tested by 2^p = 1 mod l and isprime(l).
{
my(t0=getabstime(), f=0, E=List(), E24=List(), c100=0);
forprime(p=5, 400,
  my(Z=floor(exp(cM*sqrt(p))), K=(Z-1)\(2*p), has=0, has24=0);
  for(k=1, K, my(l=2*k*p+1, r=l%8); if(r!=1 && r!=7, next);
    if(Mod(2,l)^p==1 && isprime(l), has=1; if(l%24==1 || l%24==23, has24=1; break)));
  if(!has, listput(E,p); if(p>100, c100++); if(G(p)!=1, f++; print("  B3 VIOLATION p=",p)));
  if(!has24, listput(E24,p); if(G(p)!=1, f++; print("  E24 VIOLATION p=",p)));
  if(!has && has24, f++));
print("  E cap [5,400] = ", Vec(E)); print("  #E = ", #E, " (claim 37); #(E cap (100,400]) = ", c100, " (claim 22)");
print("  #E_24 cap [5,400] = ", #E24, " of ", primepi(400)-2, " primes; E_24 \\ E = ", setminus(Set(E24),Set(E)));
if(#E!=37 || c100!=22, f++);
my(mer=[5,7,13,17,19,31,61,89,107,127]); for(i=1,#mer, if(!setsearch(Set(E),mer[i]), f++));
print("Block 4: ", f, " failures   [", (getabstime()-t0)\1000, " s]"); TOT += f;
}

\\ ---------------------------------------------------------------------------------------------
\\ Block 5 (Proposition C7 and Lemma Z, p <= 1500).  Claims:
\\  (a) C7(4): G(p) = 1  <=>  gcd(M_p, 3*2^j-1) = 1 for all 1 <= j <= p-1; and rad G(p) = rad lcm_j gcd(...);
\\  (b) Lemma Z: G(p) = prod_{gamma=1}^{p-1} gcd(M_p, 2^gamma-3) exactly, factors pairwise coprime (p <= 600);
\\  (c) C7(2) mechanism: kronecker(3, M_p) = -1 for all odd primes p <= 1500;
\\  (d) C7(1): q_p prime (BPSW) ==> G(p) = 1; C7(2): M_p prime (Lucas-Lehmer) ==> G(p) = 1;
\\  (e) 28 bad p <= 1500.
{
my(t0=getabstime(), f=0, nb=0, nq=0);
forprime(p=5, 1500, my(M=2^p-1, g=G(p), P=1, ok=1);
  for(j=1, p-1, my(h=gcd(M, 3*2^j-1)); if(h>1, ok=0; P=lcm(P,h)));
  if((g==1)!=ok, f++);
  if(g>1, nb++; if(factor(g)[,1]!=factor(P)[,1], f++));
  if(p<=600, my(Q=1, ok2=1); for(c=1, p-1, my(h=gcd(M, 2^c-3)); if(gcd(Q,h)>1, ok2=0); Q*=h); if(Q!=g || !ok2, f++));
  if(kronecker(3, M)!=-1, f++);
  if(ispseudoprime((3^p-1)/2), nq++; if(g!=1, f++)));
print("  bad p <= 1500: ", nb, " (claim 28);  p <= 1500 with q_p (BPSW-)prime: ", nq, ", all with G(p)=1");
if(nb!=28, f++);
print("Block 5: ", f, " failures   [", (getabstime()-t0)\1000, " s]"); TOT += f;
}

\\ ---------------------------------------------------------------------------------------------
\\ Block 6 (Mersenne exponents).  Claims: the odd primes p <= 2281 with M_p prime (Lucas-Lehmer, exact)
\\  are exactly 3,5,7,13,17,19,31,61,89,107,127,521,607,1279,2203,2281, and G(p) = 1 for each.
{
my(t0=getabstime(), f=0, L=List());
forprime(p=3, 2281, my(M=2^p-1, s=Mod(4,M)); for(i=1,p-2, s=s^2-2); if(s==0, listput(L,p)));
print("  Lucas-Lehmer exponents <= 2281: ", Vec(L));
if(Vec(L)!=[3,5,7,13,17,19,31,61,89,107,127,521,607,1279,2203,2281], f++);
for(i=1,#L, if(G(L[i])!=1, f++));
print("Block 6: ", f, " failures   [", (getabstime()-t0)\1000, " s]"); TOT += f;
}

\\ ---------------------------------------------------------------------------------------------
\\ Block 7 (T-criterion data).  T(D) = sum_{n<=D} log G(n), L(D) = sum_{5<=p<=D+1} floor(D/(p-1)) log p.
\\  Claims: T(D) >= L(D) for every D <= 3000 (exact: prod G(n) is divisible by prod p^floor(D/(p-1)));
\\  T(D)/(D log D) = 0.8426, 0.9256, 0.9913, 1.0501, 1.0783 and L(D)/(D log D) = 0.6142, 0.6524, 0.6850,
\\  0.7113, 0.7255 at D = 200, 500, 1000, 2000, 3000 (floating point for the ratios).
{
my(t0=getabstime(), f=0, a=1, b=1, PT=1, marks=[200,500,1000,2000,3000],
   tr=[0.8426,0.9256,0.9913,1.0501,1.0783], lr=[0.6142,0.6524,0.6850,0.7113,0.7255], j=1);
my(vG=vector(3000)); for(n=1,3000, a*=2; b*=3; vG[n]=gcd(a-1,b-1));
\\ exact divisibility: v_p(prod_{n<=D} G(n)) >= floor(D/(p-1)) for 5 <= p <= D+1 (checked at the marks)
for(i=1,#marks, my(D=marks[i], T=0., Lv=0.);
  forprime(p=5, D+1, my(e=sum(n=1,D, valuation(vG[n],p))); if(e < D\(p-1), f++); Lv += (D\(p-1))*log(p));
  for(n=1,D, T+=log(vG[n]));
  printf("  D=%5d  T/(D log D)=%.4f  L/(D log D)=%.4f\n", D, T/(D*log(D)), Lv/(D*log(D)));
  if(abs(T/(D*log(D))-tr[i])>1e-4 || abs(Lv/(D*log(D))-lr[i])>1e-4, f++));
\\ T(D) >= L(D) for every D <= 3000 (floating point sums of logs of exact integers, 50 digits)
my(T=0., cnt=0); for(D=1,3000, T+=log(vG[D]); my(Lv=0.); forprime(p=5,D+1, Lv+=(D\(p-1))*log(p)); if(T < Lv - 1e-30, cnt++));
print("  D <= 3000 with T(D) < L(D): ", cnt); f += cnt;
print("Block 7: ", f, " failures   [", (getabstime()-t0)\1000, " s]"); TOT += f;
}

\\ ---------------------------------------------------------------------------------------------
\\ Block 8 (the constant c_W).  c_W = sum_{k>=1} eps(2k)/(4k phi(2k)), eps(t) = 2^([8|t]+[12|t]).
\\  Claims: partial sum to K = 10^6 is 0.4900676...; the tail is at most 2*(zeta(2)zeta(3)/zeta(6))/K,
\\  because eps(2k)/(4k phi(2k)) <= 1/(k phi(k)) and sum_{k<=x} k/phi(k) <= (zeta(2)zeta(3)/zeta(6)) x
\\  (from k/phi(k) = sum_{d|k} mu(d)^2/phi(d)); hence 0.49007 <= c_W < 0.4901 < 1/2.
\\  The inequality sum_{k<=x} k/phi(k) <= 1.9436 x is also checked exactly for x <= 10^4.
{
my(t0=getabstime(), f=0, K=10^6, s=0.);
for(k=1, K, s += eps(2*k)/(4*k*eulerphi(2*k)));
my(Cd = zeta(2)*zeta(3)/zeta(6), tail = 2*Cd/K);
printf("  partial sum to 10^6 = %.9f;  tail bound = %.3e;  c_W in [%.7f, %.7f]  [floating point]\n", s, tail, s, s+tail);
if(abs(s-0.4900676)>5e-7 || s+tail >= 1/2, f++);
my(acc=0); for(x=1,10^4, acc += x/eulerphi(x); if(acc > Cd*x, f++));
print("Block 8: ", f, " failures   [", (getabstime()-t0)\1000, " s]"); TOT += f;
}

\\ ---------------------------------------------------------------------------------------------
\\ Block 9 (BFKS exponent bookkeeping; exact rationals).  Claims:
\\  c = 1 + (e+1/84)/3 gives 463/252, 7829/4284, 5977/3276 for e = 5/2, 42/17, 32/13;
\\  theta* = (32/13+1/84)/3 = 2701/3276; with lambda = 0, e = 32/13: c = 71/39;
\\  Theorem A: at alpha = 59/35 the exponents are 1/(2a-2) = 35/48 and 1/(a-1)-10/13 = 215/312, crossover a = 33/20;
\\  large-sieve slope criterion: d/da[(1+kappa(a-5/2))/a] at a = 5/2 equals (2/5)kappa - 4/25, zero at kappa = 2/5;
\\  the k-th moment exponent c(k) = ((2+2t)k+e+lam-1-4t)/(2k-1) has c(2) = 1+(e+lam)/3 and c(k) -> 1+t.
{
my(f=0, lam=1/84, E=[5/2,42/17,32/13], Tg=[463/252,7829/4284,5977/3276]);
for(i=1,3, if(1+(E[i]+lam)/3 != Tg[i], f++));
if((32/13+lam)/3 != 2701/3276, f++);
if(1+(32/13)/3 != 71/39, f++);
my(a=59/35); if(1/(2*a-2)!=35/48 || 1/(a-1)-10/13 != 215/312, f++);
if(solve(x=1.6,1.7, 1/(2*x-2)-(1/(x-1)-10/13)) - 33/20 > 1e-30, f++);
for(i=1,3, if(ck(2,5/6,E[i]) != Tg[i], f++));
if(abs(ck(10^9,5/6,32/13)-11/6) > 1e-8, f++);
if(subst(slope(2/5),'x,5/2)!=0 || subst(slope(1),'x,5/2)!=6/25, f++);
print("  463/252 = ", 463/252.,";  5977/3276 = ", 5977/3276., ";  theta* = ", 2701/3276., ";  71/39 = ", 71/39.);
print("Block 9: ", f, " failures"); TOT += f;
}

\\ ---------------------------------------------------------------------------------------------
\\ Block 10 (real lattices).  For p in [1000,20000] with l = 2p+1 prime and l = +-1 mod 24 (so l | G(p)),
\\  lambda_1^inf(Lambda_l) is computed by exhaustive search of the box |x|,|y| <= floor(sqrt p)+1, which
\\  contains a nonzero lattice vector by Minkowski.  Claims: 144 such l; min 0.142, median 0.634, max 0.975
\\  for lambda_1^inf/sqrt(p) (lower median v[#v\2]); every one of these l divides G(p);
\\  the virtual-lattice constant 3/(log 2 * (1/4) * sqrt(1/2)) = 24.48 (Proposition A2).
{
my(t0=getabstime(), f=0, v=List());
forprime(p=1000, 20000, my(l=2*p+1); if(isprime(l) && (l%24==1 || l%24==23),
  if(G(p)%l, f++);
  my(g=znprimroot(l), a=znlog(2,g), b=znlog(3,g), best=10^9, R=sqrtint(p)+1);
  for(x=-R, R, for(y=0, R, if((x||y) && (y>0 || x>0) && ((a*x+b*y)%(l-1))==0, best=min(best, max(abs(x),y)))));
  if(best > sqrt(p), f++);
  listput(v, best/sqrt(p))));
v = vecsort(Vec(v));
printf("  #=%d  min=%.3f  median=%.3f  max=%.3f  (median of middle pair %.3f)\n", #v, v[1], v[#v\2], v[#v], (v[#v\2]+v[#v\2+1])/2);
if(#v!=144 || abs(v[1]-0.142)>5e-4 || abs(v[#v\2]-0.634)>5e-4 || abs(v[#v]-0.975)>5e-4, f++);
my(c=3/(log(2)/4*sqrt(1/2))); printf("  A2 constant = %.3f\n", c); if(abs(c-24.48)>0.01, f++);
print("Block 10: ", f, " failures   [", (getabstime()-t0)\1000, " s]"); TOT += f;
}

\\ ---------------------------------------------------------------------------------------------
\\ Block 11 (the resultant certificate of Nguyen-Dang, Cor. 6.6, for (a,b)=(2,3)).  G(l) > 1 forces a prime
\\  q = 1 mod l dividing R_l(1) = Res_X(Phi_l(X), Phi_l(X+1)), i.e. some x in F_q with x^l = 1, x != 1 and
\\  (x+1)^l = 1.  The certificate "no such q, hence G(l) = 1" can only fire if no such q exists.  Claim: for
\\  every prime 5 <= l <= 300 such a q exists, with q < 0.6 l^2 (so the certificate never fires there).
{
my(t0=getabstime(), f=0, mq=0.);
forprime(l=5, 300, my(found=0);
  forstep(q=2*l+1, l^3, 2*l, if(isprime(q),
    my(z=Mod(znprimroot(q),q)^((q-1)/l));
    for(a=1, l-1, my(x=z^a); if((x+1)^l==1, found=q; break));
    if(found, break)));
  if(!found, f++, mq=max(mq, found/l^2)));
printf("  max over 5<=l<=300 of (least such q)/l^2 = %.4f\n", mq); if(mq >= 0.6, f++);
print("Block 11: ", f, " failures   [", (getabstime()-t0)\1000, " s]"); TOT += f;
}

print("TOTAL: ", TOT, " failures");
quit;
