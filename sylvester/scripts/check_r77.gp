\\ check_r77.gp -- checks of the numerical claims of round 77 (averaging the two-base lattice gcd g_p):
\\ the exact Chebotarev description (Proposition 2 / Theorem 1) and the 2-adic entanglement table (Theorem 1'),
\\ Lemma 3, the lattice lemmas B1-B3, the identity log G(n) = sum_{d(q)|n} Lambda(q), T(D) >= L(D) and the values
\\ of T/(D log D), M(y)/y, the bound B4 for M and W, the inequality of B10(b), and the heuristic constant.
\\ Used by round77/writeup/round77.tex and by note.tex (Section 6, sec:r77).
\\ Convention: d(q) = |<2,3> mod q| = [Z^2 : Lambda_q]; w_l = min(v_l(2^{d_l}-1), v_l(3^{d_l}-1));
\\ M(y) = sum_{l>=5 prime, d_l<=y} w_l log l;  W(y) = sum_{q prime power, l>=5, d(q)<=y} Lambda(q);
\\ G(n) = gcd(2^n-1, 3^n-1);  T(D) = sum_{n<=D} log G(n);  L(D) = sum_{5<=p<=D+1} floor(D/(p-1)) log p.
\\ Every verdict is exact (integers, rationals, modular arithmetic) except where stated: the comparisons T(D) >= L(D)
\\ for each D (real logarithms at 38 digits, margin printed; the exact divisibility behind them is checked first),
\\ the z-scores of Block 4 (statistics), and the printed ratios.  Each block prints "N failures".
default(parisize, 2^27);
default(parisizemax, 2^29);
default(format, "g.6");
T0 = getwalltime();
BF = 0; TOT = 0;
ok(c, msg) = if(!c, BF++; print("  FAIL: ", msg));
DONE = 0;
endblock(name) = if(!DONE, BF++; print("  FAIL: block did not run to completion")); print("  => ", name, ": ", BF, " failures"); TOT += BF; BF = 0; DONE = 0;

dq(q) = lcm(znorder(Mod(2, q)), znorder(Mod(3, q)));                    \\ d(q), q prime power, gcd(q,6)=1
numx(e) = my(x = 2^e[1]*3^e[2]); numerator(x) - denominator(x);         \\ u_e - v_e
\\ basis (columns) of Lambda_p, p prime >= 5, from discrete logs
latp(p) = my(g = znprimroot(p), B = matkerint(Mat([znlog(2, g), znlog(3, g), p-1]))[1..2, ]); B*qflll(B);
inlat(B, q) = Mod(2, q)^B[1,1]*Mod(3, q)^B[2,1] == 1 && Mod(2, q)^B[1,2]*Mod(3, q)^B[2,2] == 1;
\\ data of q: [M, alpha, beta] with 2 = z^alpha, 3 = z^beta for a generator z of <2,3> mod q
{qinfo(q) = my(g = znprimroot(q), ph = eulerphi(q), X2 = znlog(2, g), X3 = znlog(3, g), i = gcd([X2, X3, ph]), M = ph/i);
  [M, (X2/i) % M, (X3/i) % M];}

\\ ================================================================================================
print("--- Block 1: Proposition 2 (local form of Lambda_p in Lambda_q) against direct containment");
\\ For q = l^k, M = d(q): Lambda_p in Lambda_q  iff  for every prime r | M (r^a || M, j = v_r(p-1),
\\ s = min(v_r(x), v_r(y), j)):  j - s >= a  and  beta x - alpha y == 0 mod r^(a+s).   (x,y) = (ind 2, ind 3) mod p-1.
{ my(Q = List(), pairs = 0, hits = 0);
  forprime(l = 5, 300, listput(Q, l));
  foreach([25, 49, 121, 169, 125, 289], q, listput(Q, q));
  forprime(p = 5, 3000,
    my(g = znprimroot(p), x = znlog(2, g), y = znlog(3, g), B = latp(p));
    for(t = 1, #Q, my(q = Q[t], Iq, M, al, be, f, c, direct);
      if(q % p == 0, next);
      Iq = qinfo(q); M = Iq[1]; al = Iq[2]; be = Iq[3];
      direct = inlat(B, q);
      c = 1; f = factor(M)[, 1];
      for(k = 1, #f, my(r = f[k], a = valuation(M, r), j = valuation(p-1, r), s);
        s = min(min(if(x, valuation(x, r), j), if(y, valuation(y, r), j)), j);
        if(!(j - s >= a && (be*x - al*y) % r^(a+s) == 0), c = 0; break));
      pairs++; hits += direct;
      ok(c == direct, Str("Prop 2 p=", p, " q=", q))));
  print("  pairs (p,q): ", pairs, ", containments: ", hits);
  DONE = 1; }
endblock("Block 1 (Proposition 2 / Theorem 1)");

\\ ================================================================================================
print("--- Block 2: 2-adic and odd-r local densities: enumeration against the closed forms; the table of e_2");
\\ Parity law of (x,y) mod 2^j given j = v_2(p-1):
\\   3 !| M:  j>=3: x even, y free;   j=2: x odd, y free;    j=1: x, y free.
\\   3 | M :  j>=3: x, y even;        j=2: x odd, y even;    j=1: x free, y odd.
\\ All higher digits uniform.  Q(j) = P(condition (L_2) | j).
{cond2(x, y, j, a, al, be) = my(s = min(min(if(x, valuation(x, 2), j), if(y, valuation(y, 2), j)), j));
  j - s >= a && (be*x - al*y) % 2^(a+s) == 0;}
lawok(x, y, j, t3) = if(!t3, if(j >= 3, x%2 == 0, if(j == 2, x%2 == 1, 1)), if(j >= 3, x%2 == 0 && y%2 == 0, if(j == 2, x%2 == 1 && y%2 == 0, y%2 == 1)));
Qenum(j, a, al, be, t3) = my(n = 0, h = 0); for(x = 0, 2^j-1, for(y = 0, 2^j-1, if(lawok(x, y, j, t3), n++; h += cond2(x, y, j, a, al, be)))); h/n;
Gf(k, a) = if(k < a, 0, (2^(1-a)/3)*(1 - 4^(a-k-1)));
cls(al, be) = if(al%2 == 1 && be%2 == 0, "A", if(al%2 == 0 && be%2 == 1, "B", "C"));
{Qform(j, a, al, be, t3) = my(c = cls(al, be));
  if(!t3,
    if(j >= 3, if(j >= a, 2^(-a)*(c == "B"), 0) + Gf(j-1, a)/2,
      if(j == 2, if(a <= 2, 2^(-a)*(c != "B"), 0), if(a == 1, 1/4, 0))),
    if(j >= 3, Gf(j-1, a),
      if(j == 2, if(a <= 2, 2^(1-a)*(c == "A"), 0), if(a == 1, (c != "A")/2, 0))));}
{e2table(a, t3, c) = if(!t3, if(a == 1, 65/56, if(a == 2, 9/7, if(c == "B", 16/7, 2/7))),
                            if(a == 1, 37/28, if(a == 2, if(c == "A", 18/7, 4/7), 4/7)));}
{ my(reps = [[1,0],[1,2],[3,4],[0,1],[2,1],[4,3],[1,1],[3,1],[1,3]], cnt = 0);
  for(t3 = 0, 1, for(a = 1, 4, foreach(reps, r, for(j = 1, 6,
    ok(Qenum(j, a, r[1], r[2], t3) == Qform(j, a, r[1], r[2], t3), Str("Q(j) j=", j, " a=", a, " rep=", r, " 3|M=", t3)); cnt++))));
  print("  per-j enumerations (j<=6, a<=4, 9 representatives, both cases): ", cnt);
  \\ e_2 = 4^a sum_j 2^-j Q(j); partial sums to j = 300, tail < 4^a 2^-299
  for(t3 = 0, 1, for(a = 1, 5, foreach([[1,0],[0,1],[1,1]], r,
    my(S = sum(j = 1, 300, 2^(-j)*Qform(j, a, r[1], r[2], t3))*4^a, E = e2table(a, t3, cls(r[1], r[2])));
    ok(abs(S - E) < 4^a*2^(-299), Str("e2 a=", a, " 3|M=", t3, " class ", cls(r[1], r[2]))))));
  print("  e_2 table: 3!|M: a=1 65/56, a=2 9/7, a>=3 B 16/7, A/C 2/7;  3|M: a=1 37/28, a=2 A 18/7, B/C 4/7, a>=3 4/7");
  ok(abs(sum(j = 3, 300, 2^(-j)*Gf(j-1, 1)) - 9/112) < 2^(-290), "9/112");
  ok(abs(sum(j = 3, 300, 2^(-j)*Gf(j-1, 2)) - 1/28) < 2^(-290), "1/28");
  \\ odd r: Q(j) = sum_{t=0}^{j-a} r^-2t r^-a (1-1/r); sum_j r^-j Q(j) = r^-2a r^3/(r^3-1)
  foreach([[3,1],[3,2],[5,1],[7,1]], ra, my(r = ra[1], a = ra[2]);
    for(j = a, if(r == 3, 4, 3), my(n = 0, h = 0);
      for(x = 0, r^j-1, for(y = 0, r^j-1, my(s = min(min(if(x, valuation(x, r), j), if(y, valuation(y, r), j)), j));
        n++; h += (j - s >= a && (2*x - 1*y) % r^(a+s) == 0)));   \\ (alpha,beta) = (1,2), primitive
      ok(h/n == sum(t = 0, j-a, r^(-2*t))*r^(-a)*(1 - 1/r), Str("odd r=", r, " a=", a, " j=", j)));
    my(S = sum(j = a, 400, r^(-j)*sum(t = 0, j-a, r^(-2*t))*r^(-a)*(1 - 1/r)));
    ok(abs(S - r^(-2*a)*r^3/(r^3-1)) < r^(-390), Str("odd r sum r=", r)));
  DONE = 1; }
endblock("Block 2 (local densities, e_2 table)");

\\ ================================================================================================
print("--- Block 3: Lemma 3 (necessary condition) and the counts against Theorem 1' for ten q, p <= 10^6");
{delta(Iq) = my(M = Iq[1], f = factor(M)[, 1], P = 1, a = valuation(M, 2), t3 = (M % 3 == 0));
  for(k = 1, #f, if(f[k] > 2, P *= f[k]^3/(f[k]^3 - 1)));
  P/M^2*if(a == 0, 1, e2table(a, t3, cls(Iq[2], Iq[3])));}
generic(M) = my(f = factor(M)[, 1], P = 1); for(k = 1, #f, P *= f[k]^3/(f[k]^3 - 1)); P/M^2;
{ my(LP = List(), Lq = [5, 7, 13, 17, 71, 73, 83, 89, 97, 109], zmax = 0);
  forprime(p = 5, 10^6, listput(LP, [p, latp(p)]));
  print("  primes p: ", #LP);
  print("      l    M  a2 3|M cls   e2      obs      pred      z   generic   z_gen");
  foreach(Lq, l, my(Iq = qinfo(l), M = Iq[1], al = Iq[2], be = Iq[3], cnt = 0, N = 0, bad = 0, d, g0, z, zg);
    for(k = 1, #LP, my(p = LP[k][1]); if(p == l, next); N++;
      if(inlat(LP[k][2], l), cnt++;
        if((p-1) % M != 0 || Mod(2, p)^(be*(p-1)/M)*Mod(3, p)^(-al*(p-1)/M) != 1, bad++)));
    d = delta(Iq); g0 = generic(M);
    z = (cnt - d*N)/sqrt(d*(1-d)*N); zg = (cnt - g0*N)/sqrt(g0*(1-g0)*N);
    printf("  %5d %4d %3d %3d   %s %7s %7d %9.1f %6.2f %9.1f %7.2f\n", l, M, valuation(M, 2), M%3 == 0, cls(al, be), Str(if(M%2, 1, e2table(valuation(M,2), M%3==0, cls(al,be)))), cnt, d*N, z, g0*N, zg);
    ok(bad == 0, Str("Lemma 3 exception at l=", l));
    ok(abs(z) < 4, Str("Theorem 1' |z| >= 4 at l=", l));
    zmax = max(zmax, abs(z)));
  print("  max |z| (Theorem 1'): ", zmax);
  \\ the generic value is rejected at l = 13 (e2 = 18/7)
  DONE = 1; }
endblock("Block 3 (Lemma 3, Theorem 1' counts)");

\\ ================================================================================================
print("--- Block 4: lattice lemmas B1-B3 and the gcd g_p, 5 <= p < 3000");
\\ B1(c): l | g_p (l != p)  =>  d_l | d_p and Lambda_l = L_{p,m} := {e : (d_p/m) e in Lambda_p}, m = d_l.
\\ B3: log g_p < lambda_1(Lambda_p) <= 2 sqrt(d_p/V), V = 3/(log 2 log 3); checked as log g_p < h(e) for the two
\\ LLL-reduced basis vectors e, and as log g_p < 2 sqrt(d_p/V) (real logarithms).
{ my(cnt = 0, V = 3/(log(2)*log(3)));
  forprime(p = 5, 2999, my(g = znprimroot(p), x = znlog(2, g), y = znlog(3, g), B = latp(p), dp = dq(p), G = 0, F);
    ok(abs(matdet(B)) == dp, Str("index p=", p));
    for(j = 1, 2, G = gcd(G, numx(B[, j]))); G = abs(G); while(G % 2 == 0, G /= 2); while(G % 3 == 0, G /= 3);
    ok(G % p == 0, Str("p | g_p, p=", p));
    \\ B3 via the shortest of a short basis: g_p <= |u_e - v_e| < max(u_e, v_e)
    my(h1 = vecmin(vector(2, j, my(e = B[, j], z = 2^e[1]*3^e[2]); log(max(numerator(z), denominator(z))))));
    ok(log(G) < h1, Str("g_p < max(u,v) p=", p));
    ok(log(G) < 2*sqrt(dp/V), Str("B3 log g_p < 2 sqrt(d_p/V) p=", p));
    F = factor(G)[, 1];
    for(i = 1, #F, my(l = F[i], m, t, C); if(l == p, next); cnt++; m = dq(l);
      if(dp % m, ok(0, Str("B1(a) p=", p, " l=", l)); next);
      t = dp/m; C = matkerint(Mat([t*x, t*y, p-1]))[1..2, ];
      ok(abs(matdet(C)) == m && inlat(C, l), Str("B1(c) p=", p, " l=", l))));
  print("  pairs (p,l) with l | g_p, l != p: ", cnt);
  print("  V = ", V, ",  2/sqrt(V) = ", 2/sqrt(V));
  ok(abs(2/sqrt(V) - 1.0076) < 0.0001, "2/sqrt(V)");
  DONE = 1; }
endblock("Block 4 (B1-B3)");

\\ ================================================================================================
print("--- Block 5: B2 tower and the identity log G(n) = sum_{d(q) | n} Lambda(q)");
\\ B2: for l >= 5, d(l^k) = d_l for k <= w_l and d(l^(w_l+j)) = l^j d_l.  Identity: v_l(G(n)) = w_l + v_l(n/d_l)
\\ if d_l | n, and 0 otherwise.
GG = vector(3000, n, gcd(2^n - 1, 3^n - 1));
{ my(cnt = 0);
  forprime(l = 5, 400, my(d = dq(l), w = min(valuation(2^d - 1, l), valuation(3^d - 1, l)));
    for(k = 1, w + 2, ok(dq(l^k) == if(k <= w, d, l^(k-w)*d), Str("B2 l=", l, " k=", k)); cnt++));
  print("  tower checks (l < 400): ", cnt);
  cnt = 0;
  for(n = 1, 600, my(f = factor(GG[n]));
    for(i = 1, #f[, 1], my(l = f[i, 1], k = f[i, 2], d = dq(l), w = min(valuation(2^d - 1, l), valuation(3^d - 1, l)));
      ok(n % d == 0 && k == w + valuation(n/d, l), Str("identity n=", n, " l=", l)); cnt++));
  print("  prime factors checked (n <= 600): ", cnt);
  DONE = 1; }
endblock("Block 5 (B2, identity)");

\\ ================================================================================================
print("--- Block 6: T(D) >= L(D) and T/(D log D)");
\\ Exact: p | G(n) for every prime p >= 5 with (p-1) | n, n <= 3000.  This gives T(D) >= L(D) for all D <= 3000.
{ my(cnt = 0, T = 0., L = 0., P2 = 0., minm = 1e9);
  forprime(p = 5, 3001, forstep(n = p-1, 3000, p-1, ok(GG[n] % p == 0, Str("p | G(n) p=", p, " n=", n)); cnt++));
  print("  divisibilities p | G(k(p-1)), k(p-1) <= 3000: ", cnt);
  print("      D   T/(DlogD)   L/(DlogD)   prime-power share of T");
  for(D = 1, 3000, my(f = factor(GG[D]));
    T += log(GG[D]);
    for(i = 1, #f[, 1], if(f[i, 2] >= 2, P2 += (f[i, 2] - 1)*log(f[i, 1])));
    fordiv(D, m, if(m >= 4 && isprime(m+1), L += log(m+1)));    \\ L(D) - L(D-1) = sum_{p>=5, (p-1)|D} log p
    if(D >= 5, minm = min(minm, T - L); ok(T >= L - 1e-25, Str("T>=L at D=", D)));
    if(setsearch([200, 500, 1000, 2000, 3000], D), printf("  %5d   %8.4f    %8.4f    %6.4f\n", D, T/(D*log(D)), L/(D*log(D)), P2/T)));
  print("  min_{5<=D<=3000} (T(D) - L(D)) = ", minm);
  DONE = 1; }
endblock("Block 6 (T-criterion data)");

\\ ================================================================================================
print("--- Block 7: M(y)/y at y = 250, 500, 1000; B4 for M and W, y <= 1000; B10(b)");
\\ Completeness: if d_l <= y then a nonzero e with |e_i| <= r = floor(sqrt y) lies in Lambda_l (pigeonhole on the
\\ (r+1)^2 > y points [0,r]^2), so l divides u_e - v_e for e in the half box  a in [0,r], b in [-r,r], (a,b) > 0.
{ my(Y = 1000, r = sqrtint(Y), S = Map(), C, R = List(), Mv, Wv, B4, dw = 0, largest = [0, 0]);
  for(a = 0, r, for(b = -r, r, if(a == 0 && b <= 0, next);
    my(F = factor(abs(numx([a, b])))[, 1]); for(i = 1, #F, if(F[i] >= 5, mapput(S, F[i], 1)))));
  C = Mat(S)[, 1];
  print("  candidate primes from the box r = ", r, ": ", #C);
  for(i = 1, #C, my(l = C[i], d = dq(l), w);
    if(d <= Y, w = min(valuation(2^d - 1, l), valuation(3^d - 1, l)); listput(R, [l, d, w]);
      if(w >= 2, dw++); if(l > largest[1], largest = [l, d])));
  print("  primes with d_l <= 1000: ", #R, ";  with w_l >= 2: ", dw, ";  largest: l = ", largest[1], ", d_l = ", largest[2]);
  ok(dw == 0, "no l with w_l >= 2 and d_l <= 1000");
  \\ every prime 5 <= l <= 1001 is in the list (d_l | l-1)
  forprime(l = 5, 1001, ok(#select(z -> z[1] == l, R) == 1, Str("l <= y+1 missing: ", l)));
  Mv = vector(Y); Wv = vector(Y);
  foreach(R, z, my(l = z[1], d = z[2], w = z[3]);
    for(y = d, Y, Mv[y] += w*log(l); Wv[y] += w*log(l));
    my(j = 1); while(l^j*d <= Y, for(y = l^j*d, Y, Wv[y] += log(l)); j++));
  for(y = 1, Y, my(rr = sqrtint(y), b4 = log(6)/2*rr*(rr+1)*(2*rr+1));
    ok(Mv[y] <= Wv[y] + 1e-20 && Wv[y] <= b4, Str("B4 at y=", y)));
  print("      y    M/y    (l<=y+1)  (l>y+1)   W/y    B4 bound/y");
  foreach([250, 500, 1000], y, my(rr = sqrtint(y), small = 0., big = 0.);
    foreach(R, z, if(z[2] <= y, if(z[1] <= y+1, small += z[3]*log(z[1]), big += z[3]*log(z[1]))));
    printf("  %5d  %6.4f   %6.4f   %6.4f   %6.4f   %6.2f\n", y, Mv[y]/y, small/y, big/y, Wv[y]/y, log(6)/2*rr*(rr+1)*(2*rr+1)/y));
  \\ B10(b): sum_{non-DW l <= y+1} log l >= 2 theta(y+1) - 2 log 6 - M(y)  (all l here are non-DW)
  foreach([250, 500, 1000], y, my(th = 0., nd = 0.); forprime(l = 2, y+1, th += log(l));
    forprime(l = 5, y+1, if(Mod(2, l^2)^(l-1) != 1 || Mod(3, l^2)^(l-1) != 1, nd += log(l)));
    ok(nd >= 2*th - 2*log(6) - Mv[y] - 1e-20, Str("B10(b) y=", y)));
  DONE = 1; }
endblock("Block 7 (M(y), B4, B10)");

\\ ================================================================================================
print("--- Block 8: constants");
\\ heuristic constant sum_k eps(k)/k^2, eps(k) = 2^{[8|k]+[12|k]}:  = zeta(2)(1 + 1/64 + 1/144 + 1/576) = zeta(2) 295/288
{ my(c = zeta(2)*295/288, part = sum(k = 1, 200000, 2.^((k%8 == 0) + (k%12 == 0))/k^2));
  ok(abs(1 + 1/64 + 1/144 + 1/576 - 295/288) == 0, "295/288");
  ok(abs(part - c) < 2e-5, "partial sum");
  print("  zeta(2) = ", zeta(2), ",  zeta(2)*295/288 = ", c, ",  partial sum k<=2e5: ", part);
  \\ Lemma 4 / B4 constants: (2 sqrt D + 1)^2 <= 9D for D >= 1;  (log 6/2) r(r+1)(2r+1) <= log 6 (D^{3/2} + 1.5 D + 0.5 sqrt D)
  for(D = 1, 5000, my(r = sqrtint(D)); ok(r*(r+1)*(2*r+1) <= 2*(D^(3/2) + 1.5*D + 0.5*sqrt(D)) + 1e-9, Str("box D=", D)));
  print("  log 6 = ", log(6), ",  9 log 6 = ", 9*log(6), ",  (log 2)/3 = ", log(2)/3);
  DONE = 1; }
endblock("Block 8 (constants)");

print("TOTAL: ", TOT, " failures;  wall time ", (getwalltime() - T0)\1000, " s");
