\\ check_r75.gp -- checks for the round-75 additions: arithmetic derivatives on 1 + M_n = 2^n (Lemmas 1, 2,
\\ Theorems A, B, impossibility I2, I3, Pasten lattices), the object search (Theorems B1-B6 data), and the
\\ multi-base axis (E2, E3, S-unit certificates, barrier data).  Used by note.tex (Section 6) and by
\\ round75/writeup/building_the_tool.tex.
\\ Convention: M_n = 2^n-1, w_p = v_p(2^{ord_p 2}-1), q_p(a) = (a^{p-1}-1)/p, N' = sum_p v_p(N) N/p.
\\ Exact integer/rational arithmetic throughout; logarithms are used only to print sizes and to compare with
\\ stated decimal constants (never inside a verdict that is not also checked exactly, except the explicitly
\\ marked real-number comparisons of bounds such as log E <= 1.88 sqrt(n)).
default(parisize, 2^28); default(parisizemax, 2^29);
T0 = getwalltime(); FAILS = 0;
ok(c, msg) = if(!c, FAILS++; print("  FAIL: ", msg));
NMAX = 200;

\\ factorisations of M_n through the cyclotomic values Phi_d(2), d <= NMAX; all factors certified prime
PHI = vector(NMAX, d, factor(polcyclo(d, 2)));
{ my(P = []); for(d = 2, NMAX, P = setunion(P, Set(PHI[d][,1]~)));
  for(i = 1, #P, ok(isprime(P[i]), Str("isprime ", P[i])));
  print("--- (F) ", #P, " distinct prime factors of M_n (n <= ", NMAX, ") certified with isprime"); }
fM(n) = { my(P = [], M = 2^n - 1);
  if(n > NMAX, return(factor(M)));
  fordiv(n, d, if(d > 1, P = setunion(P, Set(PHI[d][,1]~))));
  matrix(#P, 2, i, j, if(j == 1, P[i], valuation(M, P[i]))); }
wpp(p) = valuation(2^znorder(Mod(2, p)) - 1, p);
qp(a, p) = Mod((lift(Mod(a, p^2)^(p-1)) - 1)/p, p);

print("--- (A1) Lemma 1, Lemma 2, size of M_n', Theorem B, part of M_n at primes dividing n; 2 <= n <= ", NMAX);
{ my(strict = 0, nwcases = 0, maxE = 1, nE = 0, maxL = 0., cnt = 0);
  for(n = 2, NMAX,
    my(f = fM(n), M = 2^n - 1, Mp, rad, Q, E = 1, R = 1, D, G, pmin, Om, L, np, c, u, g, T, t, e, V, wt, w2, DM);
    ok(factorback(f) == M, Str("factorisation n=", n));
    Mp = sum(i = 1, #f~, f[i,2]*(M/f[i,1]));
    rad = factorback(f[,1]); Q = M/rad; G = gcd(M, Mp); pmin = f[1,1]; Om = vecsum(f[,2]);
    D = n*2^(n-1) - Mp;
    for(i = 1, #f~,
      my(p = f[i,1], v = f[i,2], w = wpp(p), vn = valuation(n, p), vd);
      ok(v == w + vn, Str("LTE n=", n, " p=", p));
      ok(valuation(Mp, p) >= v - 1, "Lemma 1 (>=)");
      if(v % p == 0, E *= p, ok(valuation(Mp, p) == v - 1, "Lemma 1 (=)"));
      R *= p^(w - 1);
      ok(valuation(n*2^(n-1), p) == v - w, "v_p(n 2^{n-1}) = v - w_p");
      vd = if(D == 0, 10^9, valuation(D, p));
      if(v % p,
        if(w >= 2, ok(vd == vn, Str("Lemma 2, Wieferich p=", p)),
          nwcases++;
          ok(vd >= v - 1, "Lemma 2, NW (>=)");
          ok((vd > v - 1) == (qp(2, p) == Mod(-1, p)/(2*v)), Str("Lemma 2 criterion n=", n, " p=", p));
          if(vd > v - 1, strict++)),
        if(w == 1, ok(vd == v - 1, "Lemma 2, NW, p | v"))));
    ok(G == Q*E, Str("gcd(M,M') = (M/rad M) E, n=", n));
    ok(Q/gcd(Q, D) == R, Str("Lemma 2(a): Q/gcd(Q,Delta) = R(n), n=", n));
    ok(G/gcd(G, D) == R*E, Str("Lemma 2(a): G/gcd(G,Delta) = R(n) E(M_n), n=", n));
    ok(G/gcd(G, n) == R*E, "G/gcd(G,n) = R E");
    ok(log(E) <= 1.97*sqrt(n), "log E <= 1.97 sqrt n");
    if(E > 1, nE++); maxE = max(maxE, E);
    L = Mp/M;
    ok(M/pmin <= Mp && Mp <= Om*M/pmin, "M/p_min <= M' <= Omega M/p_min");
    ok(L < log(2)/log(3)*(numdiv(n) - 1) + log(n)/(3*log(3)), Str("L(M_n) bound n=", n));
    maxL = max(maxL, L*1.);
    \\ Theorem B2 (search): the part of M_n at primes dividing n is <= n 2^{omega(n) sqrt n}
    np = prod(i = 1, #f~, if(n % f[i,1] == 0, f[i,1]^f[i,2], 1));
    ok(np <= n*2^(omega(n)*sqrt(n)), "n-part bound");
    \\ Theorem B (a)-(c) for random integer weights
    wt = vector(#f~, i, random(2001) - 1000); w2 = random(2001) - 1000;
    DM = sum(i = 1, #f~, f[i,2]*wt[i]*(M/f[i,1]));
    e = DM - n*2^(n-1)*w2; V = 2*DM - n*w2*M;
    ok(V == n*w2 + 2*e, "Thm B(b)"); ok(DM % G == 0, "Thm B(a): G_n | D(M_n)");
    if(V, ok(Q <= abs(V) && abs(V) <= n*abs(w2) + 2*abs(e), "Thm B(c)"));
    \\ Theorem B(d): Bezout weights with D(2) = 1, V_n != 0, |e_n| < 3 G_n / 2
    c = vector(#f~, i, f[i,2]*(M/f[i,1])); u = vector(#c); g = 0;
    for(i = 1, #c, my(r = gcdext(g, c[i])); u = r[1]*u; u[i] = r[2]; g = r[3]);
    ok(g == G, "gcd of the coefficients v_p M/p is G_n");
    T = n*2^(n-1); t = round(T/G); if(n + 2*(G*t - T) == 0, t++);
    wt = t*u; DM = sum(i = 1, #c, wt[i]*c[i]); e = DM - T; V = n + 2*e;
    ok(DM == G*t && V != 0 && 2*abs(e) < 3*G, Str("Thm B(d) n=", n));
    cnt++);
  print("  n checked: ", cnt, "; NW cases p∤v: ", nwcases, "; strict cases (all predicted by q_p(2) = -1/(2v)): ", strict);
  print("  n with E(M_n) > 1: ", nE, "; max E(M_n) = ", maxE, "; max L(M_n) = M_n'/M_n = ", maxL); }
\\ the Wieferich examples, from full factorisations
{ my(f = fM(364), M = 2^364 - 1, Mp = sum(i = 1, #f~, f[i,2]*(M/f[i,1])), G = gcd(M, Mp), rad = factorback(f[,1]), Q = M/rad,
     R = prod(i = 1, #f~, f[i,1]^(wpp(f[i,1]) - 1)), D = 364*2^363 - Mp, pw = prod(i = 1, #f~, if(f[i,2] >= 2, f[i,1]^f[i,2], 1)));
  ok(G == 1093 && R == 1093 && Q/gcd(Q, D) == 1093, "n=364: G = R = 1093");
  ok(pw == 1093^2, "powerful part of M_364 is 1093^2");
  ok(valuation(D, 1093) == 0 && valuation(Mp, 1093) == 1, "n=364: v_1093(Delta) = v_1093(364) = 0 < v_1093(M') = 1");
  print("  n=364: omega(M_364) = ", #f~, ", G_364 = R(364) = ", G, ", powerful part = 1093^2: ", pw == 1093^2); }
ok(valuation(2^1755 - 1, 3511) == 2 && znorder(Mod(2, 3511)) == 1755 && znorder(Mod(2, 1093)) == 364, "3511^2 || M_1755, orders");
\\ local Lemma 2 checks at 1093 and 3511 for n = d, d p (M_n' mod p^v from the p-term only)
{ my(L = [[1093, 364], [1093, 728], [1093, 364*1093], [3511, 1755], [3511, 5265], [3511, 1755*3511]]);
  for(i = 1, #L, my(p = L[i][1], n = L[i][2], v = valuation(2^n - 1, p), Mloc, Dl);
    ok(v % p, "p does not divide v");
    Mloc = (v*((2^n - 1)/p)) % p^v;                 \\ M_n' mod p^v: other terms are divisible by p^v
    Dl = (n*2^(n-1) - Mloc) % p^v;
    ok(valuation(Mloc, p) == v - 1 && valuation(Dl, p) == valuation(n, p) && valuation(n, p) == v - 2,
       Str("local Lemma 2 at p=", p, " n=", n)));
  print("  local Lemma 2 at 1093 (n = 364, 728, 364*1093) and 3511 (n = 1755, 5265, 1755*3511): ok"); }

print("--- (A2) Impossibility I2 (real weights) and I3 (integer weights)");
realsys(nl) = { my(P = []); for(i = 1, #nl, P = setunion(P, Set(fM(nl[i])[,1]~)));
  my(A = matrix(#nl, #P + 1, i, j, my(n = nl[i], M = 2^n - 1); if(j == 1, -n*2^(n-1)/M, valuation(M, P[j-1]))));
  my(K = matker(A)); #K && vecmax(abs(K[1,])) > 0; }
ok(!realsys([2, 3, 6]), "I2: n = 2,3,6 force D(2) = 0");
ok(realsys([2, 3]) && realsys([2, 6]) && realsys([3, 6]), "I2: any two of 2,3,6 allow D(2) != 0");
{ my(nl = select(n -> n != 6, [2..120]));
  ok(realsys(nl), "I2: n in [2,120] minus {6} allow D(2) != 0");
  ok(!realsys([2..120]), "I2: n in [2,120] force D(2) = 0"); }
\\ explicit: h(3) = 4w/3, h(7) = 12w/7, 2h(3)+h(7) = 92w/21 != 64w/21
ok(2*4/3 + 12/7 == 92/21 && 6*2^5/63 == 64/21, "I2 explicit numbers");
intsys(nl) = { my(P = [2]); for(i = 1, #nl, P = setunion(P, Set(fM(nl[i])[,1]~)));
  my(A = matrix(#nl, #P, i, j, my(n = nl[i], M = 2^n - 1, p = P[j]); if(p == 2, -n*2^(n-1), valuation(M, p)*(M/p))));
  my(K = matkerint(A), g = 0); for(j = 1, #K, g = gcd(g, K[1,j])); g; }
{ my(T = [[[4,20], 5], [[3,21], 7], [[4,20,3,21], 35], [[2,6], 3]]);
  for(i = 1, #T, my(g = intsys(T[i][1])); ok(g == T[i][2], Str("I3 gcd of D(2) on ", T[i][1], " is ", g)));
  my(Q = [[11, 10], [13, 12], [17, 8], [31, 5], [5, 4], [7, 3], [3, 2]]);
  for(i = 1, #Q, my(q = Q[i][1], d = Q[i][2], g = intsys([d, q*d]));
    ok(znorder(Mod(2, q)) == d && wpp(q) == 1 && g % q == 0, Str("I3 at q=", q, ": gcd ", g)));
  my(g = intsys([364])); ok(g % 1093 == 0, Str("I3 at the Wieferich prime 1093 (n = 364 alone): gcd ", g));
  print("  I3 gcds: {4,20}: 5, {3,21}: 7, {4,20,3,21}: 35, {2,6}: 3; q | gcd for q = 3,5,7,11,13,17,31; 1093 | gcd for n=364 alone (gcd ", g, ")"); }

print("--- (A3) Remark I4: fixed weights w(p) = round(p log2 p), w(2) = 2: |e_n| <= Omega M_n/(2 p_min) + n + 2");
{ my(lo = oo, hi = 0, small = List()); localprec(200);
  for(n = 10, NMAX, my(f = fM(n), M = 2^n - 1, DM, e, a, Om = vecsum(f[,2]), pmin = f[1,1]);
    DM = sum(i = 1, #f~, f[i,2]*round(f[i,1]*log(f[i,1])/log(2))*(M/f[i,1]));
    e = DM - n*2^n; a = log(abs(e))/log(2)/n; lo = min(lo, a); hi = max(hi, a);
    ok(abs(M*log(M)/log(2) - n*2^n) <= n + 2, "|M log2 M - n 2^n| <= n+2");
    ok(abs(e) <= Om*M/(2*pmin) + n + 2, Str("I4 bound n=", n));
    if(a < 0.9, listput(small, [n, #f~, round(100*log(pmin)/log(2)/n)/100.])));
  print("  10 <= n <= ", NMAX, ": log2|e_n|/n in [", round(1000*lo)/1000., ", ", round(1000*hi)/1000., "]; ", #small,
        " values of n with log2|e_n|/n < 0.9, as [n, omega, log2(p_min)/n]: ", small); }

print("--- (A4) Pasten lattices T(1, M_n): min |psi(xi_2)| = G_n/gcd(G_n, n) (n <= ", NMAX, ", 364) and exact minimal sup-norms");
latbasis(n) = { my(f = fM(n), M = 2^n - 1, w = #f~, a);
  a = vector(w + 1, i, if(i == 1, -n*2^(n-1), f[i-1,2]*(M/f[i-1,1])));
  my(K = matkerint(Mat(a))); K*qflll(K); }
latmin(n) = { my(K = latbasis(n), best = oo, G, S, m = #K[,1]);
  if(#K == 1, return(vecmax(abs(K[,1]))));
  for(j = 1, #K, if(K[1,j], best = min(best, vecmax(abs(K[,j])))));
  G = K~*K; S = qfminim(G, m*best^2, , 0);
  for(j = 1, #S[3], my(v = K*S[3][,j]); if(v[1], best = min(best, vecmax(abs(v)))));
  best; }
{ for(n = 2, NMAX, my(K = latbasis(n), g = 0, M = 2^n - 1, f = fM(n), G);
    G = gcd(M, sum(i = 1, #f~, f[i,2]*(M/f[i,1])));
    for(j = 1, #K, g = gcd(g, K[1,j]));
    ok(g == G/gcd(G, n), Str("min psi(xi_2) at n=", n)));
  my(K = latbasis(364), g = 0); for(j = 1, #K, g = gcd(g, K[1,j])); ok(g == 1093, "min psi(xi_2) = 1093 at n = 364"); }
LATN = [6, 10, 12, 13, 18, 20, 21, 24, 28, 30];
LATEXP = [5, 13, 8, 53248, 28, 13, 87, 28, 50, 31];
{ for(i = 1, #LATN, my(n = LATN[i], m = latmin(n));
    ok(m == LATEXP[i], Str("lattice min n=", n, ": ", m));
    printf("  n=%d omega=%d min ||psi|| = %d  eta = %.3f\n", n, #fM(n)~, m, log(m)/log(2)/n)); }
\\ Pasten Example 3.6: for M_n prime the lattice is Z (1, n 2^{n-1})
{ forprime(n = 2, 127, if(isprime(2^n - 1), ok(latmin(n) == n*2^(n-1), Str("Pasten Ex. 3.6 n=", n)))); }
\\ the table of mean eta by omega, recomputed from the round-75 data log (n <= 400)
{ my(Ls = readstr("data/r75_lattice_minima.log"), S = vector(8), C = vector(8), MN = vector(8, k, oo), MX = vector(8), cnt = 0, mxL = 0, mxE = 0, extra = 0, nf = 0);
  for(i = 1, #Ls, my(s = Ls[i], tok, kv = Map());
    tok = strsplit(s, " ");
    for(j = 1, #tok, my(z = strsplit(tok[j], "=")); if(#z == 2, mapput(kv, z[1], z[2])));
    if(!mapisdefined(kv, "n") || !mapisdefined(kv, "exact"), next);
    nf++; mxL = max(mxL, eval(mapget(kv, "L"))); mxE = max(mxE, eval(mapget(kv, "log2E"))); extra += eval(mapget(kv, "extraNW"));
    ok(eval(mapget(kv, "bad")) == 0, "run2 bad flag");
    if(mapget(kv, "exact") != "1" || eval(mapget(kv, "log2normmin")) <= 0, next);
    my(n = eval(mapget(kv, "n")), om = eval(mapget(kv, "om")), eta = eval(mapget(kv, "log2normmin"))/n, k = min(om, 8));
    S[k] += eta; C[k]++; cnt++; MN[k] = min(MN[k], eta); MX[k] = max(MX[k], eta));
  print("  run2.log: ", nf, " factored n <= 400; max L = ", mxL, "; max log2 E = ", mxE, "; strict NW cases = ", extra);
  print("  ", cnt, " exact minima; by omega = 1..7, >=8: counts ", C, "; mean eta ", vector(8, k, round(1000*S[k]/C[k])/1000.),
        "; min ", vector(8, k, round(1000*MN[k])/1000.), "; max ", vector(8, k, round(1000*MX[k])/1000.));
  ok(nf == 362 && round(100*mxL) == 220 && round(100*mxE) == 158 && extra == 170, "run2 summary");
  ok(cnt == 356 && C == [12, 29, 30, 22, 34, 33, 26, 170], "eta table counts");
  ok(vector(8, k, round(1000*S[k]/C[k])) == [1137, 399, 328, 286, 264, 237, 215, 165], "eta table means");
  ok(vector(8, k, round(1000*MN[k])) == [1000, 145, 83, 95, 152, 165, 109, 72], "eta table minima");
  ok(vector(8, k, round(1000*MX[k])) == [1264, 625, 435, 395, 360, 371, 340, 349], "eta table maxima");
  ok(vecmax(MX[3..8]) < 1/2 && vecmax(MX[2..8]) < 1, "family SDC numerics: eta < 1/2 for omega >= 3, < 1 for omega >= 2"); }

print("--- (B) object search: test data, index certificates, transfer, von Staudt");
GEN = [[3,11],[7,5],[14,29],[17,3],[18,5],[18,7],[18,37],[18,331],[19,7],[19,13],[19,43],[19,137],[20,281],[22,13],[22,673],\
       [23,13],[26,71],[28,19],[28,23],[30,7],[31,7],[31,79],[33,233],[38,17],[38,127],[40,11],[40,17],[40,307],[10,487],[11,71],[13,863]];
LTEP = [[6,3],[18,3],[54,3],[20,5],[100,5],[21,7],[42,7],[42,3],[147,7],[110,11],[156,13],[84,7]];
{ my(TR = List(), mxi = 0);
  listput(TR, [2, 364, 1093]); listput(TR, [2, 1755, 3511]); listput(TR, [2, 728, 1093]); listput(TR, [2, 1092, 1093]);
  for(i = 1, #LTEP, my(n = LTEP[i][1], p = LTEP[i][2]); ok(wpp(p) == 1 && valuation(2^n - 1, p) == valuation(n, p) + 1, "LTE panel");
    listput(TR, [2, n, p]));
  listput(TR, [4, 182, 1093]); listput(TR, [4, 1755, 3511]);
  for(i = 1, #GEN, my(a = GEN[i][1], r = GEN[i][2], d = znorder(Mod(a, r)));
    ok(Mod(a, r^2)^(r-1) == 1, Str("base-", a, " Wieferich at ", r)); mxi = max(mxi, (r-1)/d); listput(TR, [a, d, r]));
  ok(#TR == 49, "49 true tests");
  ok(mxi == 6 && (1093-1)/364 == 3 && (3511-1)/1755 == 2 && (1093-1)/znorder(Mod(4,1093)) == 6, "indices: max 6; 1093: 3; 3511: 2");
  my(W = (n, K, J) -> my(D = divisors(n)); n*prod(k = 1, K, prod(j = 1, #D, (k*D[j] + 1)^J)));
  my(pass = (K, J) -> sum(i = 1, #TR, my(a = TR[i][1], n = TR[i][2], r = TR[i][3]); valuation(W(n, K, J), r) >= valuation(a^n - 1, r) - 1));
  ok(pass(6, 1) == 49, "index certificate K=6, J=1 passes all 49 true tests");
  ok(#binary(W(364, 3, 1)) == 198 && #binary(W(1755, 3, 1)) == 316 && #binary(W(364, 6, 1)) == 436, "index certificate sizes");
  print("  49 true tests (4 base-2 Wieferich, 12 LTE, 2 base-4, 31 other bases), max index 6; K=6,J=1 certificate passes ", pass(6, 1),
        "/49 at ", #binary(W(364, 6, 1)), " bits (n=364); K=3,J=1: ", #binary(W(364, 3, 1)), " bits");
  \\ fake profile of a base-free certificate at r = 1093, n = 364: v_r(W) is fixed, so it fails once the depth exceeds v_r(W)+1
  my(c = valuation(W(364, 6, 2), 1093), prof = []);
  for(K = 2, 10, my(a = lift(Mod(2, 1093^K)^(1093^(K+2))), v); if(a % 2, a += 1093^K);
    v = valuation(lift(Mod(a, 1093^(K+6))^364 - 1), 1093); prof = concat(prof, [[K, v, c >= v - 1]]));
  print("  K=6,J=2 certificate: v_1093(W_364) = ", c, "; fakes [depth K, v_1093(a^364-1), pass]: ", prof);
  ok(prof[1][3] && !prof[#prof][3], "frozen profile");
  ok(round(12107/1093*10) == 111 && round(12107/3511*10) == 34, "chance counts"); }
\\ Theorem D(a)/B4: v_r(2 - omega) = w_r; transfer for random polynomials
{ forprime(r = 3, 4000, my(om = teichmuller(2 + O(r^8))); ok(valuation(2 - om) == min(wpp(r), 8), Str("v_r(2-omega) r=", r)));
  my(bad = 0);
  foreach([1093, 3511], r, my(om = teichmuller(2 + O(r^10)));
    for(t = 1, 3000, my(F = Pol(vector(7, i, random(2*r^3) - r^3)), a = valuation(subst(F, x, 2), r), b = valuation(subst(F, x, om)));
      if(subst(F, x, 2) == 0, next); if(min(a, 2) != min(b, 2), bad++)));
  ok(bad == 0, "transfer min(v F(2), w) = min(v F(omega), w)");
  print("  v_r(2-omega) = w_r for r < 4000, 1093, 3511 (incl. both Wieferich primes); transfer on 6000 random F: ", bad, " failures"); }
{ my(m = 1092, B = 1, F);
  fordiv(m, d, if(isprime(d + 1), B *= d + 1));
  F = (2^(m+1) - 2)/B;
  ok(denominator(F) == 1 && valuation(F, 1093) == 1, "von Staudt F_1092(2): integer, v_1093 = w - 1 = 1");
  fordiv(m, d, my(r = d + 1); if(isprime(r) && r > 2 && m % r, ok(valuation(F, r) == valuation(2^m - 1, r) - 1, "von Staudt loses one digit")));
  print("  von Staudt candidate (2^1093-2)/B_1092: ", #binary(F), " bits"); }

print("--- (C) multi-base axis");
ok(abs(3/(log(2)*log(3)) - 3.9396) < 1e-4, "constant 3/(log2 log3) = 3.9396");
ok(vector(12, k, sum(m = 0, k, binomial(k, m)^2)) == vector(12, k, binomial(2*k, k)), "sum C(k,m)^2 = C(2k,k)");
\\ E2: Lambda_p = Lambda_{p^2} iff 2 and 3 are both Wieferich at p (p < 20000)
{ my(bad = 0);
  forprime(p = 5, 20000, my(dp = lcm(znorder(Mod(2, p)), znorder(Mod(3, p))), dp2 = lcm(znorder(Mod(2, p^2)), znorder(Mod(3, p^2))));
    if((dp2 == dp) != (qp(2, p) == 0 && qp(3, p) == 0), bad++));
  ok(bad == 0, "E2 equivalence"); print("  E2 (Lambda_p = Lambda_{p^2} iff 2, 3 both Wieferich) for 5 <= p < 20000: ", bad, " failures"); }
\\ E3: primes p <= 2*10^6 with |<2,3> mod p| < 3 log^2 p/(log 2 log 3); explicit short vectors
{ my(L = List());
  forprime(p = 5, 2*10^6, my(o2 = znorder(Mod(2, p)), o3, d);
    if(o2 > 3.94*log(p)^2, next);
    o3 = znorder(Mod(3, p)); d = lcm(o2, o3);
    if(d < 3*log(p)^2/(log(2)*log(3)), listput(L, [p, d])));
  ok(#L == 28 && L[#L][1] == 6553, "E3 list: 28 primes, largest 6553");
  for(i = 1, #L, my(p = L[i][1], found = 0, P2 = p^2, A2 = 2*logint(P2, 2), A3 = 2*logint(P2, 3));
    for(e1 = -A2, A2, for(e2 = -A3, A3,
      my(u = 2^max(e1, 0)*3^max(e2, 0), v = 2^max(-e1, 0)*3^max(-e2, 0));
      if(!found && u != v && u < P2 && v < P2 && (u - v) % p == 0,
        found = 1;
        ok((u - v) % P2 != 0 && (qp(2, p) != 0 || qp(3, p) != 0), Str("E3 certificate at p=", p)))));
    ok(found, Str("E3 short vector at p=", p)));
  print("  E3: ", #L, " primes <= 2e6, largest ", L[#L][1], " (|<2,3>| = ", L[#L][2], "); each has u != v < p^2 with p | u - v"); }
\\ S-unit certificates: coprime {2,3}-units u > v with p | u - v, p^2 > u, p > 3
{ my(B = 10^14, U = List(), cert = Map(), np = 0, P, W2 = 0, W3 = 0, dec = vector(13));
  for(a = 0, logint(B, 2), for(b = 0, logint(B\2^a, 3), listput(U, 2^a*3^b)));
  U = vecsort(Vec(U));
  for(i = 1, #U, for(j = 1, i - 1, my(u = U[i], v = U[j]); if(gcd(u, v) != 1, next); np++;
    my(f = factor(u - v)[,1]); for(k = 1, #f, my(p = f[k]); if(p > 3 && p^2 > u && !mapisdefined(cert, p), mapput(cert, p, [u, v])))));
  P = vecsort(Mat(cert)[,1]~);
  for(i = 1, #P, my(p = P[i], uv = mapget(cert, p));
    ok((uv[1] - uv[2]) % p^2 != 0 && (qp(2, p) != 0 || qp(3, p) != 0), "certificate");
    if(qp(2, p) == 0, W2++); if(qp(3, p) == 0, W3++));
  for(e = 2, 14, dec[e-1] = #select(x -> x < 10^e, P));
  ok(#U == 720 && np == 2053 && #P == 1292, "certificate counts");
  ok(dec == [23, 98, 207, 360, 540, 726, 861, 989, 1101, 1176, 1225, 1259, 1292], "cumulative counts");
  ok(W2 == 1 && W3 == 1 && qp(2, 1093) == 0 && qp(3, 1093) != 0 && 3^7 - 1 == 2*1093 && qp(3, 11) == 0, "1093 via 3^7-1; 11 base-3 Wieferich");
  print("  units <= 1e14: ", #U, "; coprime pairs: ", np, "; certified primes: ", #P, "; cumulative below 10^2..10^14: ", dec);
  \\ data for barrier MB5: quality of the {2,3}-free part of u - v; share of pairs with P(u-v)^2 > u
  my(rows = []);
  for(e = 1, 13, my(tot = 0, good = 0, mq = 0.);
    for(i = 1, #U, my(u = U[i]); if(u < 10^e || u >= 10^(e+1), next);
      for(j = 1, i - 1, my(v = U[j], d); if(gcd(u, v) != 1, next);
        d = u - v; d /= 2^valuation(d, 2)*3^valuation(d, 3); if(d == 1, next);
        tot++; my(f = factor(d)); if(f[#f~, 1]^2 > u, good++);
        mq = max(mq, log(d)/log(factorback(f[,1])))));
    rows = concat(rows, [[e, tot, good, round(mq*10000)/10000.]]));
  print("  [decade e, pairs with u in [10^e,10^(e+1)), P(u-v)^2 > u, max log d'/log rad d']: ", rows);
  ok(round(rows[13][4]*10000) == 12367 && rows[13][2] == 269 && rows[13][3] == 160, "decade 13 data"); }
\\ Lehmer congruences (recalled) for 7 <= p < 3000
{ my(bad = 0);
  forprime(p = 7, 3000, my(H = vector(p\2, j, Mod(1, p)/j), h2 = sum(j = 1, p\2, H[j]), h3 = sum(j = 1, p\3, H[j]));
    if(h2 != -2*qp(2, p) || h3 != -3/2*qp(3, p), bad++));
  ok(bad == 0, "Lehmer congruences"); print("  Lehmer: H_[p/2] = -2 q_p(2), H_[p/3] = -(3/2) q_p(3) mod p for 7 <= p < 3000: ", bad, " failures"); }
{ my(dw = 0); forprime(p = 5, 10^6, if(Mod(2, p^2)^(p-1) == 1 && Mod(3, p^2)^(p-1) == 1, dw++)); ok(dw == 0, "no doubly Wieferich p < 10^6");
  print("  primes 5 <= p < 10^6 Wieferich for both 2 and 3: ", dw); }
{ foreach([1093, 3511], p, ok(select(a -> a % p && Mod(a, p^2)^(p-1) == 1, [2..200]) == [2, 4, 8, 16, 32, 64, 128], Str("Wieferich bases <= 200 at ", p)));
  print("  Wieferich bases <= 200 at 1093 and 3511: exactly the powers of 2"); }

print("total wall time ", (getwalltime() - T0)/1000., " s; failures: ", FAILS);
quit;
