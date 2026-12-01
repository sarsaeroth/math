\\ check_r82.gp -- exact checks for round 82: Erdos's h(p) = b_p (Erdos Problem #770 at primes),
\\ the constants of Theorems F4, G1, G2, and the heavy class of the two-base mass at Y = 2000.
\\ Each block states its claims first and prints "N failures".  Exact integer/rational arithmetic
\\ unless a line says "floating point".  Run: gp -q check_r82.gp < /dev/null   (about 30 s, stack capped at 400 MB)
\\ Notation: b_p = least prime b with gcd_{q<=b prime}(q^p-1) = 1 (= Erdos's h(p));
\\ G(n) = gcd(2^n-1,3^n-1); d_l = |<2,3> mod l| = lcm(ord_l 2, ord_l 3).
default(realprecision, 50); default(parisizemax, 400000000);
TOT = 0;

\\ b_p straight from the definition (the referee's function, round82/V_verify_bp/compute/bp_indep.gp):
\\ running gcd g, q^p reduced modulo g, no factoring.
bp(p) = {
  my(g = 2^p - 1, q = 2);
  while (g > 1,
    q = nextprime(q + 1);
    g = gcd(g, lift(Mod(q, g)^p) - 1));
  q;
}
\\ least positive integer outside the subgroup of order p of F_l^* (l = 1 mod p)
nl(l, p) = my(n = 2); while (Mod(n, l)^p == 1, n++); n;

\\ ---------------------------------------------------------------------------------------------
\\ Block 1 (b_p for 5 <= p < 10^4).  Claims (referee's recomputation, out.txt):
\\  (a) 1227 primes, 111 with b_p > 3;
\\  (b) records (5,3),(11,5),(179,7),(239,13),(1499,17),(5279,23);
\\  (c) histogram 3:1116, 5:77, 7:15, 11:8, 13:7, 17:2, 19:1, 23:1;
\\  (d) b_p > 3 iff G(p) > 1 (definition), checked for every p;
\\  (e) 58 primes 5 <= p < 4000 have b_p > 3 (bad p);
\\  (f) b_p < (log p)^1.85 for 100 < p < 10^4 (floating point);
\\  (g) the identity b_p = max over primes l | 2^p-1 of n_l (least integer outside H_l), 5 <= p <= 97,
\\      using the full factorisation of 2^p-1 (for l not dividing 2^p-1, n_l = 2).
{
my(t0=getabstime(), f=0, n=0, bad=0, bad4000=0, rec=0, recs=List(), H=Map(), c, b, viol=0, idf=0);
forprime(p = 5, 10^4 - 1,
  b = bp(p); n++;
  if (b > 3, bad++; if (p < 4000, bad4000++));
  if ((b > 3) != (gcd(2^p-1, 3^p-1) > 1), f++; print("  (d) fails at p=", p));
  if (b > rec, rec = b; listput(recs, [p, b]));
  if (p > 100 && b >= log(p)^1.85, viol++);
  if (mapisdefined(H, b, &c), mapput(H, b, c+1), mapput(H, b, 1)));
forprime(p = 5, 97,
  my(fa = factor(2^p-1)[,1], mx = 0);
  for (i = 1, #fa, mx = max(mx, nl(fa[i], p)));
  if (mx != bp(p), idf++; print("  (g) fails at p=", p)));
my(hist = Mat(H), recv = Vec(recs));
print("  primes=", n, "  bad(b_p>3)=", bad, "  bad below 4000=", bad4000);
print("  records=", recv);
print("  histogram=", hist);
print("  violations of b_p<(log p)^1.85 (100<p<10^4): ", viol, "   identity failures (p<=97): ", idf);
if (n != 1227 || bad != 111, f++);
if (recv != [[5,3],[11,5],[179,7],[239,13],[1499,17],[5279,23]], f++);
if (hist != [3,1116;5,77;7,15;11,8;13,7;17,2;19,1;23,1], f++);
if (bad4000 != 58, f++);
f += viol + idf;
TOT += f; printf("Block 1: %d failures; time %.1f s\n", f, (getabstime()-t0)/1000.);
}

\\ ---------------------------------------------------------------------------------------------
\\ Block 2 (b_p for 5 <= p < 10^5 and the record p = 19319).  Claims (BP_LADDER Sec. 5 and the
\\ referee's recomputation): 9590 primes, 652 bad; histogram 8938/443/90/49/39/19/7/4/1 for
\\ b_p = 3,5,7,11,13,17,19,23,29; records as in Block 1 plus (19319,29); max b_p = 29;
\\ b_{19319} = 29 because l = 38639 = 2*19319+1 is prime, every prime <= 23 is a quadratic residue mod l
\\ and 29 is not; no violation of b_p < (log p)^1.85 for 100 < p < 10^5 (floating point);
\\ sum_{5<=p<10^5} 1/log p = 938.75 and bad/sum = 0.6945 (floating point).
{
my(t0=getabstime(), f=0, n=0, bad=0, rec=0, recs=List(), H=Map(), c, b, viol=0, s=0., l=38639);
forprime(p = 5, 10^5 - 1,
  b = bp(p); n++; s += 1./log(p);
  if (b > 3, bad++);
  if (b > rec, rec = b; listput(recs, [p, b]));
  if (p > 100 && b >= log(p)^1.85, viol++);
  if (mapisdefined(H, b, &c), mapput(H, b, c+1), mapput(H, b, 1)));
my(hist = Mat(H), recv = Vec(recs));
printf("  primes=%d  bad=%d  sum 1/log p=%.2f  ratio=%.4f\n", n, bad, s, bad/s);
print("  records=", recv);
print("  histogram=", hist);
if (n != 9590 || bad != 652, f++);
if (hist != [3,8938;5,443;7,90;11,49;13,39;17,19;19,7;23,4;29,1], f++);
if (recv != [[5,3],[11,5],[179,7],[239,13],[1499,17],[5279,23],[19319,29]], f++);
if (abs(s - 938.75) > 0.01 || abs(bad/s - 0.6945) > 0.0001, f++);
f += viol;
\\ the record witness
if (!isprime(l) || l != 2*19319+1, f++);
forprime(q = 2, 23, if (kronecker(q, l) != 1, f++));
if (kronecker(29, l) != -1, f++);
if (nl(l, 19319) != 29, f++);
TOT += f; printf("Block 2: %d failures; time %.1f s\n", f, (getabstime()-t0)/1000.);
}

\\ ---------------------------------------------------------------------------------------------
\\ Block 3 (alpha_0 and the F4 algebra).  Claims:
\\  (a) alpha_0 = (5+sqrt 37)/6 is a root of 3a^2-5a-1, exactly (in Q(sqrt 37)); alpha_0 = 1.847127...;
\\  (b) the identity 3(a-1)(a - 1/(a-1) - 2/3) = 3a^2-5a-1 as rational functions, so for a > 1:
\\      1/(a-1) + 2/3 < a  <=>  3a^2-5a-1 > 0  <=>  a > alpha_0 (the other root is negative);
\\  (c) with 1-tau in place of 2/3 the condition is a^2+(tau-2)a-tau > 0 (exact identity); tau = 1/3
\\      gives (3a^2-5a-1)/3, tau = 1 gives the golden ratio (1+sqrt 5)/2;
\\  (d) for 1 < a <= 2: 2/(a-1)+4/3 > a/(a-1) and 1/(a-1)+2/3 >= 5/3 (exact, as rational functions);
\\  (e) F1' beats F1 iff a > 2: 2/a - 1/(a-1) = (a-2)/(a(a-1)).
{
my(f=0, w=quadgen(148), a0=(5+w)/6, a='a, t='t);   \\ w = sqrt(37)
if (w^2 != 37, f++);
if (3*a0^2 - 5*a0 - 1 != 0, f++);
my(a0r = (5+sqrt(37))/6);
printf("  alpha_0 = %.10f\n", a0r);
if (abs(a0r - 1.847127) > 1e-6, f++);
if ((5-sqrt(37))/6 >= 0, f++);
if (3*(a-1)*(a - 1/(a-1) - 2/3) != 3*a^2-5*a-1, f++);
if ((a-1)*(a - 1/(a-1) - (1-t)) != a^2+(t-2)*a-t, f++);
if (subst(a^2+(t-2)*a-t, t, 1/3) != (3*a^2-5*a-1)/3, f++);
if (subst(subst(a^2+(t-2)*a-t, t, 1), a, quadgen(5)) != 0, f++);   \\ quadgen(5) = golden ratio
\\ (d): 2/(a-1)+4/3 - a/(a-1) = (2-a)/(a-1) + 4/3 > 0 for 1<a<=2; 1/(a-1) >= 1 for 1<a<=2
if (2/(a-1)+4/3 - a/(a-1) != (2-a)/(a-1) + 4/3, f++);
if (2/a - 1/(a-1) != (a-2)/(a*(a-1)), f++);
\\ sign agreement on a grid (exact rationals): 1/(a-1)+2/3 < a  <=>  3a^2-5a-1 > 0
for (k = 1, 1000, my(x = 1 + k/1000); if ((1/(x-1)+2/3 < x) != (3*x^2-5*x-1 > 0), f++));
TOT += f; printf("Block 3: %d failures\n", f);
}

\\ ---------------------------------------------------------------------------------------------
\\ Block 4 (G1, three bases).  Claims:
\\  (a) there are m^2+m+1 sublattices of Z^3 of prime index m, and each e != 0 mod m lies in m+1 of
\\      them (brute force over P^2(F_m) for m = 5, 7, 11);
\\  (b) int_0^s (N-(2t+1)^r) dt with s = (N^(1/r)-1)/2 equals r/(2(r+1)) N^(1+1/r) - N/2 + 1/(2(r+1)),
\\      exactly, for r = 2..6 (in the variable c = N^(1/r));
\\  (c) (3/8) 2^(-4/3) log 2 = 0.10315 (floating point), and for r = 2 the constant is
\\      log 2/(3*2^(3/2)) = 0.0817 (B11);
\\  (d) (m^r-1)/(m^(r-1)-1) > m for r = 2..6, m = 2..50.
{
my(f=0, c='c, t='t);
foreach([5,7,11], m,
  my(pts = List());
  for (x = 0, m-1, for (y = 0, m-1, for (z = 0, m-1,
    my(v = [x,y,z]); if (v != [0,0,0],
      my(i = if (x, 1, if (y, 2, 3))); if (v[i] == 1, listput(pts, v))))));
  if (#pts != m^2+m+1, f++);
  for (x = 0, m-1, for (y = 0, m-1, for (z = 0, m-1, my(e = [x,y,z]);
    if (e != [0,0,0], my(cnt = 0); for (j = 1, #pts, if ((pts[j]*e~) % m == 0, cnt++));
      if (cnt != m+1, f++))))));
for (r = 2, 6,
  my(N = c^r, s = (c-1)/2, F = intformal(N - (2*t+1)^r, t), I = subst(F, t, s) - subst(F, t, 0));
  if (I != r/(2*(r+1))*c^(r+1) - c^r/2 + 1/(2*(r+1)), f++));
my(k3 = 3/8*2^(-4/3)*log(2), k2 = log(2)/(3*2^(3/2)));
printf("  G1 constant (3/8)2^(-4/3)log2 = %.6f ; B11 constant = %.6f\n", k3, k2);
if (abs(k3 - 0.10315) > 0.000005, f++);
if (abs(k2 - 0.0817) > 0.00005, f++);
for (r = 2, 6, for (m = 2, 50, if ((m^r-1)/(m^(r-1)-1) <= m, f++)));
TOT += f; printf("Block 4: %d failures\n", f);
}

\\ ---------------------------------------------------------------------------------------------
\\ Block 5 (G2 constants).  Claims, with tau = 1/3, sigma = 1/300:
\\  (a) bad-lattice share 8/27 < 1/2;
\\  (b) Chernoff: Pr(X >= 2mu) <= exp(mu(e^t-1) - 2 mu t) at t = log 2, exponent 1 - 2 log 2 = -0.386 < -1/3;
\\  (c) middle range: 6 mu log y = 12 sigma y^(1/3) = 0.0400 y^(1/3)  <  (1/4) log 2 * tau * 2^(-1/3) = 0.045846;
\\  (d) far range: 1.5 sigma = 0.005 < (1/4) log 2 = 0.1733 (coefficients of y^(4/3) and y^2);
\\  (e) total load fraction 1/4 + (1/4)(0.04/0.045846) = 0.468 < 1/2;
\\  (f) mass constant 3 sigma/2 = 1/200;
\\  (g) (iv): 3 sigma 2^(1/3) < 1 (coefficient in log G^V(n) <= n^(1/3) log n).
{
my(f=0, tau=1/3, sig=1/300);
if (8/27 >= 1/2, f++);
my(ch = 1 - 2*log(2));
if (ch >= -1/3, f++);
my(mid = 12*sig, rhs = 1/4*log(2)*tau*2^(-1/3));
printf("  12 sigma = %.4f ; (1/4)log2*tau*2^(-1/3) = %.6f ; Chernoff exponent = %.4f\n", mid, rhs, ch);
if (mid != 1/25, f++);
if (abs(rhs - 0.045846) > 0.0000005 || mid >= rhs, f++);
if (3/2*sig != 1/200 || 3/2*sig >= 1/4*log(2), f++);
my(tot = 1/4 + 1/4*mid/rhs);
printf("  total load fraction = %.4f\n", tot);
if (tot >= 1/2 || abs(tot - 0.468) > 0.001, f++);
if (3*sig/2 != 1/200, f++);
if (3*sig*2^(1/3) >= 1, f++);
TOT += f; printf("Block 5: %d failures\n", f);
}

\\ ---------------------------------------------------------------------------------------------
\\ Block 6 (the two-base mass at Y = 2000; round 82 A, claims C1-C3).  Every prime l >= 5 with d_l <= Y
\\ divides G(m) for m = d_l <= Y, and conversely every prime factor l >= 5 of G(m) has d_l | m.  So the
\\ primes with d_l <= Y are the prime factors >= 5 of G(1), ..., G(Y).  Claims:
\\  (a) there are 442 such primes, and M(Y)/Y = 1.5798, split as 0.9690 (l <= Y+1), 0.5746
\\      (Y+1 < l <= Y^{3/2}) and 0.0361 (l > Y^{3/2}) (floating point for the ratios);
\\  (b) the primes l > Y^{3/2} with d_l <= Y are exactly 101921, 119191, 145501, 165313, 264331, 316201,
\\      with d_l = 1568, 1370, 1940, 1968, 1602, 1860 (the heavy class; Matthews' bound allows ~10^4);
\\  (c) no l with d_l <= Y has w_l >= 2.
{
my(t0=getabstime(), f=0, Y=2000, X=Y^(3/2), L=Map(), lim=10^5);
for (m = 1, Y,
  my(g = gcd(2^m-1, 3^m-1), fa);
  if (g > 1,
    fa = factor(g, lim);              \\ trial division to 10^5, then factor the cofactor fully
    my(P = List());
    for (i = 1, #fa~, my(q = fa[i,1]);
      if (isprime(q), listput(P, q), my(fq = factor(q)[,1]); for (j = 1, #fq, listput(P, fq[j]))));
    for (i = 1, #P, my(l = P[i]); if (l >= 5 && !mapisdefined(L, l), mapput(L, l, 1)))));
my(Ls = Mat(L)[,1], m1=0., m2=0., m3=0., big=List(), nw=0);
for (i = 1, #Ls,
  my(l = Ls[i], d = lcm(znorder(Mod(2,l)), znorder(Mod(3,l))), w = 1);
  if (d > Y, f++; print("  d_l > Y for l=", l));
  while (Mod(2, l^(w+1))^d == 1 && Mod(3, l^(w+1))^d == 1, w++);
  if (w >= 2, nw++);
  if (l <= Y+1, m1 += w*log(l), if (l <= X, m2 += w*log(l), m3 += w*log(l); listput(big, [l, d]))));
my(bigv = vecsort(Vec(big), 1));
printf("  #primes with d_l<=%d: %d ; M/Y=%.4f: l<=Y+1 %.4f, (Y+1,Y^1.5] %.4f, >Y^1.5 %.4f\n",
       Y, #Ls, (m1+m2+m3)/Y, m1/Y, m2/Y, m3/Y);
print("  heavy class (l > Y^1.5, d_l): ", bigv);
if (#Ls != 442, f++);
if (abs((m1+m2+m3)/Y - 1.5798) > 0.0001 || abs(m1/Y - 0.9690) > 0.0001 || abs(m2/Y - 0.5746) > 0.0001
    || abs(m3/Y - 0.0361) > 0.0001, f++);
if (bigv != [[101921,1568],[119191,1370],[145501,1940],[165313,1968],[264331,1602],[316201,1860]], f++);
foreach([101921,119191,145501,165313,264331,316201], l, if (!isprime(l) || l <= X, f++));
if (nw != 0, f++);
TOT += f; printf("Block 6: %d failures; time %.1f s\n", f, (getabstime()-t0)/1000.);
}

printf("check_r82.gp: total %d failures\n", TOT);
quit;
