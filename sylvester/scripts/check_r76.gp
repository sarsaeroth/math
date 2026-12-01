\\ check_r76.gp -- exact checks for the round-76 additions: the floor/remainder class REM (Lemma F, Lemma F',
\\ Theorem W, Lemma T, Theorem R3(b), index sizes, carries for Omega(M_n) <= 2), the two-base axis (the lattice gcd
\\ g_p, Proposition 5, Proposition 6, the exception p = 2081), and the family SDC for omega(M_n) = 2 (Proposition C0,
\\ Theorems C1, C2, exact lattice minima).  Used by note.tex (Section 6) and by round76/writeup/round76.tex.
\\ Convention: M_n = 2^n-1, N = n 2^(n-1), w_p = v_p(2^{ord_p 2}-1), q_p(a) = (a^{p-1}-1)/p.
\\ Exact integer/rational arithmetic in every verdict.  Real numbers are used only (i) to print sizes, (ii) for the
\\ lift "nearest to p log_2 p" of the LFQ recipe (precision 400 digits, far above the 121 digits of the largest p),
\\ (iii) for the eta bounds of Theorem C2(e), which are inequalities between logarithms with a margin printed.
\\ Each block prints "N failures".  Prime certification: isprime (proved) for p < 2^64 and the small factors;
\\ ispseudoprime (BPSW) for the large cofactors q of M_n, as in the project's data runs.
default(parisize, 2^28);
default(parisizemax, 2^29);
default(realprecision, 400);
default(format, "g.8");
if(default(realprecision) < 400, error("precision not set"));
T0 = getwalltime();
BF = 0; TOT = 0;
ok(c, msg) = if(!c, BF++; print("  FAIL: ", msg));
DONE = 0;
endblock(name) = if(!DONE, BF++; print("  FAIL: block did not run to completion")); print("  => ", name, ": ", BF, " failures"); TOT += BF; BF = 0; DONE = 0;
qp(a, p, m) = ((lift(Mod(a, p^(m+1))^(p-1)) - 1)/p) % p^m;   \\ q_p(a) mod p^m

\\ ================================================================================================
print("--- Block 1: Lemma F  (a^n-1)/p == -n q_p(a) (mod p^v), v = v_p(a^n-1)");
{ my(cnt = 0);
  for(n = 1, 300, my(M = 2^n - 1);
    forprime(p = 3, 400, if(M % p == 0, my(v = valuation(M, p));
      ok(((M/p) + n*qp(2, p, v)) % p^v == 0, Str("F base 2 n=", n, " p=", p)); cnt++)));
  foreach([[364,1093],[728,1093],[1092,1093],[364*1093,1093],[1755,3511],[3510,3511]], c,
    my(n = c[1], p = c[2], v, Mp);
    \\ M_n mod p^(v+1) suffices: compute 2^n mod p^(v+2) with v <= 3
    Mp = lift(Mod(2, p^6)^n) - 1; v = valuation(Mp, p); ok(v >= 2 && v <= 4, "valuation range");
    ok(((Mp/p) + n*qp(2, p, v)) % p^v == 0, Str("F named case ", c)); cnt++);
  foreach([3,5,6,7,10,12], a,
    for(n = 1, 60, my(M = a^n - 1);
      forprime(p = 3, 400, if(a % p && M % p == 0, my(v = valuation(M, p));
        ok(((M/p) + n*qp(a, p, v)) % p^v == 0, Str("F base ", a, " n=", n, " p=", p)); cnt++))));
  print("  pairs checked: ", cnt);  DONE = 1; }
endblock("Lemma F");

\\ ================================================================================================
print("--- Block 2: Lemma F', Theorem W (identity, solvability <=> G_n | V*, carry formula), random weights");
\\ M_n factored by factor() for n <= 90 (all factors certified by isprime)
{ my(cnt = 0, cntS = 0);
  setrand(76);
  for(n = 2, 90, my(M = 2^n - 1, f = factor(M), N = n*2^(n-1), Mp, G);
    for(i = 1, #f~, ok(isprime(f[i,1]), "isprime"));
    Mp = sum(i = 1, #f~, f[i,2]*M/f[i,1]); G = gcd(M, Mp);
    for(trial = 1, 5,
      my(c = vector(#f~, i, random(2001) - 1000), c2 = random(41) - 20, DM, e, V);
      DM = sum(i = 1, #f~, c[i]*f[i,2]*M/f[i,1]); e = DM - N*c2; V = n*c2 + 2*e;
      \\ Lemma F': e == -(n/2)(2 v q_p(2) c_p + c_2) mod p^v
      for(i = 1, #f~, my(p = f[i,1], v = f[i,2], P = p^v);
        ok(Mod(e, P) == -Mod(n, P)/2*(2*v*Mod(qp(2, p, v), P)*c[i] + c2), Str("F' n=", n, " p=", p)); cnt++);
      \\ Theorem W(b): V/(2M) = sum c_p v_p/p - n c_2/2 (exact rational identity)
      ok(V/(2*M) == sum(i = 1, #f~, c[i]*f[i,2]/f[i,1]) - n*c2/2, Str("W identity n=", n));
      \\ Theorem B(a) of [R75]: G_n | V
      ok(V % G == 0, "G_n | V_n"));
    \\ Theorem W(d): the residue congruences 2 v_p q_p(2) c_p == -(c_2 + 2E/n) (mod p^{w_p}) and p^{v_p(n)} | E
    \\ are solvable at every odd p | M_n iff G_n | V* (V* = n c_2 + 2E); random E and E forced into G-classes
    for(trial = 1, 6,
      my(c2 = random(21) - 10, E, Vs, solv = 1);
      E = if(trial <= 3, random(10^6), (G*random(10^4) - n*c2)/2);
      if(denominator(E) != 1, E = (G*(2*random(10^4)+1) - n*c2)/2);
      if(denominator(E) != 1, next);
      Vs = n*c2 + 2*E;
      for(i = 1, #f~, my(p = f[i,1], v = f[i,2], s = valuation(n, p), w = v - s, P = p^w, A, B);
        if(E % p^s, solv = 0; break);
        A = Mod(2*v*qp(2, p, w), P);
        \\ B = -(c_2 + 2E/n) mod p^w, with 2E/n := (2E/p^s)/(n/p^s)
        B = -(Mod(c2, P) + Mod(2*E/p^s, P)/Mod(n/p^s, P));
        if(valuation(lift(B), p) < min(valuation(lift(A), p), w), solv = 0; break));
      ok(solv == (Vs % G == 0), Str("W(d) n=", n, " E=", E)); cntS++));
  print("  F' congruences: ", cnt, "; solvability tests: ", cntS);  DONE = 1; }
endblock("Lemma F' / Theorem W");

\\ ================================================================================================
print("--- Block 3: deep fakes, Lemma T, Theorem R3(b)");
teich(r, K) = { my(x = Mod(2, r^K)); for(i = 1, K + 2, x = x^r); x };   \\ Teichmueller lift of 2 mod r^K
\\ an r-fake of depth kappa in the class 2 mod Dm (requires v_r(Dm) <= w_r): a == omega + r^kappa (mod r^(kappa+1))
fake(n, r, kappa, Dm) = { my(K = kappa + 1, om = lift(teich(r, K)), Dr = r^valuation(Dm, r), D0 = Dm/Dr);
  lift(chinese(Mod((om + r^kappa) % r^K, r^K), Mod(2, D0))) + r^K*D0*3; }
{ my(cnt = 0);
  \\ v_r(2 - omega_r) = w_r and v_r(a^n - 1) = kappa at fakes
  foreach([[364,1093],[1755,3511],[20,41],[11,23]], c, my(n = c[1], r = c[2], w = valuation(2^znorder(Mod(2,r)) - 1, r));
    ok(valuation(2 - lift(teich(r, w + 3)), r) == w, Str("v_r(2-omega) n=", n));
    for(kappa = w + 1, 8, my(a = fake(n, r, kappa, 1));
      ok(valuation(a - lift(teich(r, kappa + 2)), r) == kappa, "depth");
      ok(valuation(lift(Mod(a, r^(kappa+3))^n) - 1, r) == kappa, Str("v_r(a^n-1)=kappa n=", n, " k=", kappa)); cnt++));
  \\ Lemma T: W_C(a) = C floor((a^n-1)/M_n) on a == 2 (mod M_n): v_r W_C(a) = v_r(C) + kappa - w_r
  foreach([[364,1093,[1,1093,7*1093]],[20,41,[1,41]],[11,23,[1,23]]], c,
    my(n = c[1], r = c[2], M = 2^n - 1, w = valuation(M, r));
    foreach(c[3], C, for(kappa = w + 1, 8,
      my(a = fake(n, r, kappa, M), Wv);
      ok(a % M == 2 % M, "class of 2 mod M_n");
      \\ exact: floor((a^n-1)/M) = (a^n-1)/M here; valuation computed modulo r^(kappa+w+3)
      Wv = valuation(C, r) + valuation(lift(Mod(a, r^(kappa + w + 4))^n) - 1, r) - w;
      ok(Wv == valuation(C, r) + kappa - w, "Lemma T"); cnt++)));
  \\ Theorem R3(b): C floor(3/a) is C at a = 2 and 0 for a >= 4
  ok(floor(3/2) == 1 && vecmax(vector(100, a, floor(3/(a+3)))) == 0, "R3(b)");
  print("  fake and transfer cases: ", cnt);  DONE = 1; }
endblock("deep fakes / Lemma T / R3(b)");

\\ ================================================================================================
print("--- Block 4: sizes of index certificates (smuggled INDEX)");
Widx(n, K, J) = n*prod(i = 1, #divisors(n), my(d = divisors(n)[i]); prod(k = 1, K, (k*d + 1)^J));
{ my(b1 = #binary(Widx(364, 3, 1)), b2 = #binary(Widx(1755, 3, 1)), b3 = #binary(Widx(364, 6, 1)));
  print("  K=3,J=1: n=364: ", b1, " bits; n=1755: ", b2, " bits.  K=6,J=1, n=364: ", b3, " bits");
  print("  M_364^(1/2) = 2^", (364 + log(1 - 2.^-364)/log(2))/2, "; 0.9*364 = ", 0.9*364, "; 0.9*1755 = ", 0.9*1755);
  ok(b1 == 198 && b2 == 316 && b3 == 436, "index sizes");
  ok(b1 > 182 && b1 < 327 && b2 < 1579, "rung comparisons");  DONE = 1; }
endblock("index sizes");

\\ ================================================================================================
print("--- Block 5: LFQ carries when Omega(M_n) <= 2, n >= 4 (Theorem W(c): k in {-1,0}; data: k = 0 in all 40)");
\\ smaller prime factor p of M_n for the squarefree omega = 2 exponents n <= 400 (from the project's factor data;
\\ re-verified here: p prime, q = M_n/p BPSW-prime, p < q)
{OM2 = [[4,3],[9,7],[11,23],[23,47],[37,223],[41,13367],[49,127],[59,179951],[67,193707721],[83,167],[97,11447],
 [101,7432339208719],[103,2550183799],[109,745988807],[131,263],[137,32032215596496435569],[139,5625767248687],
 [149,86656268566282183151],[167,2349023],[197,7487],[199,164504919713],[227,26986333437777017],[241,22000409],
 [269,13822297],[271,15242475217],[281,80929],[293,40122362455616221971122353],[347,14143189112952632419639],
 [373,25569151],[379,180818808679]];}
MERS = [5,7,13,17,19,31,61,89,107,127];
lfq(n, fl) = { my(M = 2^n - 1, N = n*2^(n-1), DM = 0, Lam = 2);
  for(i = 1, #fl, my(p = fl[i], v = valuation(M, p), w = v - valuation(n, p), P = p^w, A, B, g, rho, c);
    A = (2*v*qp(2, p, w)) % P; B = (-Lam) % P; g = gcd(A, P);
    if(B % g, return([0, "unsolvable"]));
    rho = if(P/g > 1, lift(Mod(B/g, P/g)/Mod(A/g, P/g)), 0);
    c = rho + (P/g)*round((p*log(p)/log(2) - rho)/(P/g));
    DM += c*v*M/p);
  [1, (DM - 2*N)/M] };
{ my(cnt = 0, zero = 0);
  foreach(MERS, n, ok(isprime(2^n - 1), "Mersenne prime"); my(r = lfq(n, [2^n-1])); ok(r[1] && denominator(r[2]) == 1, "carry integral");
    ok(r[2] == 0 || r[2] == -1, "k in {-1,0}"); cnt++; zero += (r[2] == 0));
  foreach(OM2, c, my(n = c[1], p = c[2], M = 2^n - 1, q = M/p, r);
    ok(M % p == 0 && isprime(p) && ispseudoprime(q) && p < q, Str("omega=2 data n=", n));
    r = lfq(n, [p, q]); ok(r[1] && denominator(r[2]) == 1, "carry integral");
    ok(r[2] == 0 || r[2] == -1, Str("k in {-1,0} n=", n)); cnt++; zero += (r[2] == 0));
  print("  cases: ", cnt, "; carry k = 0 in ", zero);
  ok(cnt == 40 && zero == 40, "k = 0 in all 40");  DONE = 1; }
endblock("LFQ carries");

\\ ================================================================================================
print("--- Block 6: omega(M_n) = 2: Proposition C0, psi* identity, exact minima m_n, Theorems C1, C2");
dotp(u, v) = sum(i = 1, #u, u[i]*v[i]);
supn(u) = vecmax(abs(u));
\\ all (t, x, y) in Z^3 with A x + B y = N t: exact Gauss-reduced basis, complete enumeration of |v|^2 <= 3U^2.
\\ returns [m, list of minimal vectors with t != 0, number of enumerated vectors]; m = 0 if no vector of sup <= U.
exactmin(A, B, N, U) = { my(g = gcd(A, B), t0 = g/gcd(g, N), b1, b2, gg, k, R2, mu, s2, ymax, best = 0, arg = List(), cnt = 0);
  gg = gcdext(A, B); k = N*t0/g;
  b1 = [0, B/g, -A/g]; b2 = [t0, gg[1]*k, gg[2]*k];
  if(A*b2[2] + B*b2[3] != N*b2[1], error("basis"));
  while(1, if(dotp(b2, b2) < dotp(b1, b1), my(tmp = b1); b1 = b2; b2 = tmp);
    my(r = round(dotp(b1, b2)/dotp(b1, b1))); if(r == 0, break); b2 = b2 - r*b1);
  mu = dotp(b1, b2)/dotp(b1, b1); s2 = dotp(b2, b2) - mu^2*dotp(b1, b1);
  R2 = 3*U^2; ymax = sqrtint(floor(R2/s2)) + 1;
  for(y = -ymax, ymax, my(rem = R2 - y^2*s2, wd, c);
    if(rem < 0, next);
    wd = sqrtint(floor(rem/dotp(b1, b1))) + 2; c = -y*mu;
    for(x = floor(c) - wd, ceil(c) + wd, my(v = x*b1 + y*b2); cnt++;
      if(v[1] != 0 && supn(v) <= U,
        if(best == 0 || supn(v) < best, best = supn(v); arg = List([v]), if(supn(v) == best, listput(arg, v))))));
  [best, Vec(arg), cnt] };
\\ m_n from omega2.log (round 76 C) for the 29 exponents of the round-75 data
{MREF = Map([4,4; 6,5; 9,33; 11,117; 23,1898; 37,1381858; 41,1644239; 49,790321; 59,2314529779; 67,54858722279;
 83,2314787; 97,12710279473; 101,5629892638694866; 103,13890785241365395; 109,23323798460976920; 131,9061139;
 137,2183106107093504479118; 139,4363628456416604558438; 149,109750142301393582983718; 167,921490812106343;
 197,11042868293; 199,5385311853346334624471431; 227,148078244060715394186672243406073150; 241,116648337076314721;
 269,51394035581820221; 271,62962256750772842411119; 281,1840410354521; 373,243860493107078773;
 379,12391572355823173369790539]);}
{ my(rows = List(), nU = 0, nB = 0, nMid = 0, l2 = log(2));
  \\ C0 shape: every omega = 2 exponent in the list is prime, the square of l with M_l prime (then p = M_l), or 6
  foreach(OM2, c, my(n = c[1], p = c[2], q = (2^n - 1)/p, l);
    ok(isprime(n) || (issquare(n, &l) && isprime(l) && isprime(2^l - 1) && p == 2^l - 1), Str("C0 shape n=", n));
    ok(n % p && n % q, "p, q do not divide n");
    ok(valuation(2^n - 1, p) == 1 && valuation(2^n - 1, q) == 1, "squarefree"));
  \\ squarefree cases
  foreach(OM2, c, my(n = c[1], p = c[2], M = 2^n - 1, q = M/p, N = n*2^(n-1), U, res, m, eta, beta, reg, psis = [2*p, n*p^2, n]);
    \\ Theorem C2(b): psi* = (2p, n p^2, n) satisfies q x + p y = N t
    ok(q*psis[2] + p*psis[3] == N*psis[1], Str("psi* n=", n));
    U = min(n*p^2, if(q^2 <= N, ceil(N/q), sqrtint(N) + 1));
    res = exactmin(q, p, N, U); m = res[1];
    ok(m > 0, Str("enumeration found no vector n=", n));
    \\ Theorem C2(a), C1
    ok(m*(p + q) >= N, "C2(a) lower");
    ok(m <= n*p^2, "C2(b) upper");
    if(q^2 <= N, ok(m*q <= N, "C2(a) upper N/q"), ok(m^2 <= N, "C2(a) upper sqrt N"));
    \\ Theorem C2(d): q > n p^2 (n + 2p) (implied by q >= 4 n p^3 since n < 2p) => m = n p^2, minimal vectors +-psi*
    ok(n < 2*p, "n < 2p");
    reg = if(q >= 4*n*p^3, "U", if(q^2 <= N, "B", "Mid"));
    if(reg == "U", nU++; ok(m == n*p^2 && #res[2] == 2 && Set(res[2]) == Set([psis, -psis]), Str("C2(d) n=", n)),
      if(reg == "B", nB++, nMid++));
    \\ Theorem C2(e): beta + (log2 n - 2)/n < eta <= min(2 beta + log2 n/n, 1/2 + log2(n/2)/n)  (exact forms)
    ok(4*m > n*p, "eta lower (exact: 4m > np)");
    ok(m <= n*p^2 && 2*m <= n*sqrtint(2^n) + n, "eta upper (exact: 2m <= n 2^(n/2))");
    ok(4*m^2 <= n^2*2^n, "eta <= 1/2 + log2(n/2)/n");
    if(q^2 <= N && n >= 9, ok(4*m^2 > N, "balanced: eta > 1/2 + (log2 n - 3)/(2n)"); ok(m^2 > 2^n, "balanced: eta > 1/2"));
    if(mapisdefined(MREF, n), ok(mapget(MREF, n) == m, Str("m_n differs from omega2.log n=", n)));
    eta = log(m)/(n*l2); beta = log(p)/(n*l2);
    listput(rows, [n, reg, round(log(p)/l2*10)/10., m, round(eta*1000)/1000., res[3]]));
  \\ the non-squarefree case n = 6: M = 3^2 * 7, A = 42, B = 9, N = 192
  my(r6 = exactmin(42, 9, 192, 64));
  ok(r6[1] == 5, "n = 6: m = 5"); ok(17*r6[1] >= 64 && r6[1] <= 8, "n = 6: C1 bounds 64/17 <= m <= 8");
  ok(mapget(MREF, 6) == 5, "n = 6 reference");
  print("  [n, regime, log2 p, m_n, eta_n, vectors enumerated]:");
  for(i = 1, #rows, print("   ", rows[i]));
  print("  regimes among 30 squarefree: U ", nU, ", B ", nB, ", Mid ", nMid, ";  n = 6: m = ", r6[1]);
  ok(#rows == 30, "30 squarefree cases");  DONE = 1; }
endblock("omega = 2 SDC");

\\ ================================================================================================
print("--- Block 7: two bases: g_p, Proposition 5(a)-(d), the exception 2081, Proposition 6");
num(e) = { my(x = 2^e[1]*3^e[2]); numerator(x) - denominator(x) };
p6(x) = { while(x % 2 == 0, x /= 2); while(x % 3 == 0, x /= 3); abs(x) };
\\ LLL basis of Lambda_p = {e : 2^e1 3^e2 == 1 mod p} via discrete logarithms
Lbasis(p) = { my(g = znprimroot(p), B = matkerint(Mat([znlog(2, g), znlog(3, g), p - 1]))); B = B[1..2,]; B*qflll(B) };
gpp(p) = { my(B = Lbasis(p), G = 0); for(j = 1, 2, G = gcd(G, num(B[,j]))); p6(G) };
isDW(p) = Mod(2, p^2)^(p-1) == 1 && Mod(3, p^2)^(p-1) == 1;
Gn(n) = gcd(2^n - 1, 3^n - 1);
{ my(big = List(), eqp = 0, np = 0);
  forprime(p = 5, 2999, my(g = gpp(p), d = lcm(znorder(Mod(2, p)), znorder(Mod(3, p))), w2, w3);
    np++;
    ok(g % p == 0, "p | g_p");
    ok((valuation(g, p) == 1) == !isDW(p), Str("Prop 5(a) p=", p));
    \\ Prop 5(c): g_p | G(d_p) | G(p-1); d_p = |<2,3> mod p| = lcm of the two orders (cyclic group)
    ok(Gn(d) % g == 0 && Gn(p - 1) % Gn(d) == 0, Str("Prop 5(c) p=", p));
    \\ Prop 5(d) at n = p-1: v_p(G(p-1)) = min(w_p(2), w_p(3))
    w2 = valuation(lift(Mod(2, p^4)^(p-1)) - 1, p); w3 = valuation(lift(Mod(3, p^4)^(p-1)) - 1, p);
    ok(valuation(Gn(p - 1), p) == min(w2, w3), "Prop 5(d)");
    \\ the basis really spans Lambda_p: index d_p
    ok(abs(matdet(Lbasis(p))) == d, "index of Lambda_p");
    if(g >= p^2, listput(big, p)); if(g == p, eqp++));
  print("  primes 5 <= p < 3000: ", np, "; g_p >= p^2 at ", Vec(big), "; g_p = p at ", eqp);
  ok(Vec(big) == [2081], "only exception 2081");  DONE = 1; }
endblock("Proposition 5, p < 3000");

print("--- Block 8: the exception p = 2081 and the range p < 2*10^4");
{ my(g = gpp(2081), f = factor(g), big = List(), eqp = 0, np = 0);
  print("  g_2081 = ", g, " = ", f, ";  2081^2 = ", 2081^2, ";  DW(2081) = ", isDW(2081));
  ok(f == [17,1;521,1;2081,1] && g > 2081^2 && !isDW(2081), "2081");
  \\ 17 and 521 divide g_2081 because Lambda_2081 is contained in Lambda_17 and Lambda_521
  foreach([17, 521], q, my(B = Lbasis(2081)); for(j = 1, 2, ok(Mod(2, q)^B[1,j]*Mod(3, q)^B[2,j] == 1, "Lambda_p in Lambda_q")));
  forprime(p = 5, 20000, my(g2 = gpp(p)); np++; if(g2 >= p^2, listput(big, p)); if(g2 == p, eqp++);
    ok((valuation(g2, p) == 1) == !isDW(p), "Prop 5(a) up to 2e4"));
  print("  primes 5 <= p < 20000: ", np, "; g_p >= p^2 at ", Vec(big), "; g_p = p at ", eqp, " (", round(1000.*eqp/np)/10., "%)");
  ok(np == 2260 && Vec(big) == [2081] && eqp == 1876, "counts 2260 / 2259 / 1876");  DONE = 1; }
endblock("2081 and p < 2e4");

print("--- Block 9: Proposition 6 (Teichmueller pair) and the constants of Lemma 1");
{ foreach([[7,3],[11,3],[13,4]], c, my(p = c[1], K = c[2], A, B, BL, G = 0);
    \\ primes A == omega_p(2), B == omega_p(3) mod p^K (first primes in the progressions)
    my(o2 = lift(Mod(2, p^K)^(p^(K-1))), o3 = lift(Mod(3, p^K)^(p^(K-1))));
    A = o2; while(!isprime(A), A += p^K); B = o3; while(!isprime(B) || B == A, B += p^K);
    ok(Mod(A, p^2)^(p-1) == 1 && Mod(B, p^2)^(p-1) == 1, "both Wieferich");
    BL = Lbasis(p);
    for(j = 1, 2, my(x = A^BL[1,j]*B^BL[2,j], d = numerator(x) - denominator(x)); ok(Mod(x, p) == 1, "same Lambda_p");
      while(d % A == 0, d /= A); while(d % B == 0, d /= B); G = gcd(G, d));
    ok(valuation(G, p) >= K && abs(G) >= p^2, Str("Prop 6 p=", p));
    print("  p = ", p, ", K = ", K, ": A = ", A, ", B = ", B, ", v_p(g_p(A,B)) = ", valuation(G, p)));
  my(V = 3/(log(2)*log(3)));
  print("  V = vol{h <= 1} = ", V, ";  V/4 = ", V/4, ";  V/2 = ", V/2);
  ok(abs(V - 3.9396) < 1e-4 && V/4 > 0.984 && V/2 < 1.97, "constants");  DONE = 1; }
endblock("Proposition 6 / constants");

print("TOTAL failures: ", TOT, ";  wall time ", (getwalltime() - T0)/1000., " s");
quit;
