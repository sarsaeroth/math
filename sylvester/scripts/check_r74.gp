\\ check_r74.gp -- checks for the round-74 additions (Section "Specific points, orbits, continued fractions and digits").
\\ Convention: w_p = v_p(2^{p-1}-1), q_p(a) = (a^{p-1}-1)/p, x_p = {q_p(2)/p}, y_p = {2^{p-1}/p^2}, d = ord_p 2.
\\ Exact integer/rational arithmetic throughout, except: Fourier coefficients S_h (floating, realprecision 38),
\\ the Pisot fractional parts (floating with realprecision chosen above the size of lambda^{p-1}), and the
\\ L-values of the Walum remark (digamma, realprecision 38).
default(parisize, 2^28); default(parisizemax, 2^29); default(realprecision, 38);
qp(a, p) = lift(Mod((lift(Mod(a, p^2)^(p-1)) - 1)/p, p));    \\ q_p(a) mod p
isW(p) = (Mod(2, p^2)^(p-1) == 1);
wpb(a, p) = valuation(lift(Mod(a, p^8)^(p-1) - 1), p);
orbit(p) = my(N = p^2, v = List(), t = 1); until(t == 1, listput(v, t); t = 2*t % N); vecsort(Vec(v));
\\ star discrepancy of the sorted integer points a_1<...<a_n viewed as a_i/N:  max_i max(i/n - a_i/N, a_i/N - (i-1)/n)
dstar(v, N) = my(n = #v, m = 0); for(i = 1, n, m = max(m, max(i/n - v[i]/N, v[i]/N - (i-1)/n))); m;
\\ Dedekind sums by reciprocity (Euclid), checked against the definition in check_r73.gp
ds(h, k) = h = h % k; if(h == 0, 0, (h/k + k/h + 1/(h*k))/12 - 1/4 - ds(k, h));
R12(x, K) = K/x + x/K + 1/(x*K) - 3;
T0 = getwalltime();

print("--- (T1) orbit dictionary: (i)-(v),(vii) and the discrepancy bounds; odd p < 400, p = 1093, 3511");
{ my(bad = 0, cnt = 0, Pl = concat(primes([3, 400]), [1093, 3511]));
  for(i = 1, #Pl, my(p = Pl[i], N = p^2, d = znorder(Mod(2, p)), tau = znorder(Mod(2, N)), O = orbit(p), nw = !isW(p),
      Ap, inv, cont, D);
    cnt++;
    inv = (vecsort(apply(a -> (a + p) % N, O)) == O);              \\ (iii)
    cont = (vecsearch(O, 1 + p) > 0);                              \\ (iv)
    Ap = if(p < 400, vecsort(select(a -> a % p && (Mod(a, p)^d == 1), [1..N-1])), 0);   \\ A_p (p < 400 only)
    D = dstar(O, N);
    if(nw != (tau == p*d) || nw != inv || nw != cont || (p < 400 && nw != (O == Ap)) || nw != (D < 1/(2*d)), bad++; print("  FAIL eq p=", p));
    if(nw && D > 1/p, bad++; print("  FAIL D*<=1/p at p=", p));
    if(nw && d == p-1 && D > 1/(p*(p-1)), bad++; print("  FAIL D*<=1/(p(p-1)) at p=", p));
    if(!nw && (D < 1/(2*d) || D < (logint(p, 2) + 1)/d - 1/p), bad++; print("  FAIL W bounds at p=", p));
    if(!nw, printf("  p=%d (Wieferich): d=%d, D*=%.4f, 1/(2d)=%.6f, (floor(log2 p)+1)/d-1/p=%.4f\n", p, d, D, 1./(2*d), (logint(p,2)+1.)/d - 1./p)));
  print("  primes ", cnt, "  failures ", bad); }

print("--- (T1vi) S_h(O_p) = 0 for all p not dividing h (NW, 3 <= p <= 31); |S_1| at 1093, 3511; Parseval value p(p-1)d");
{ my(bad = 0);
  forprime(p = 3, 31, my(N = p^2, O = orbit(p));
    for(h = 1, N-1, if(h % p, my(S = sum(i = 1, #O, exp(2*Pi*I*h*O[i]/N))); if(abs(S) > 1e-25, bad++))));
  print("  NW p <= 31, all h mod p^2 with p !| h: failures ", bad);
  foreach([1093, 3511], p, my(N = p^2, O = orbit(p), d = #O);
    printf("  p=%d: |S_1| = %.2f;  sum over p!|h of |S_h|^2 predicted p(p-1)d = %d\n", p, abs(sum(i = 1, d, exp(2*Pi*I*O[i]/N))), p*(p-1)*d));
  \\ Parseval value checked exactly for the fake orbit H_d at small NW p (same shape as the Wieferich orbit)
  my(bad2 = 0);
  forprime(p = 5, 23, my(N = p^2, d = znorder(Mod(2, p)), H = select(a -> a % p && Mod(a, N)^d == 1, [1..N-1]), tot = 0.);
    for(h = 1, N-1, if(h % p, tot += abs(sum(i = 1, #H, exp(2*Pi*I*h*H[i]/N)))^2));
    if(abs(tot - p*(p-1)*d) > 1e-20, bad2++));
  print("  Parseval sum_{p!|h}|S_h(H_d)|^2 = p(p-1)d for 5 <= p <= 23: failures ", bad2); }

print("--- (T1viii,ix) y_p = x_p + 1/p^2; ||2^{p-1}/p^2|| > 1/p^2 iff NW (then >= (p-1)/p^2); binary window, odd p < 10^6");
{ my(bad = 0, Wl = List(), win0 = List());
  forprime(p = 3, 10^6, my(N = p^2, h = lift(Mod(2, N)^(p-1)), y = h/N, r = qp(2, p), m = logint(p - 1, 2) + 1, nrm, wd);
    \\ m = ceil(log2 p) for p odd (not a power of 2)
    if(y != r/p + 1/N, bad++);
    nrm = min(y, 1 - y);
    if(r == 0, listput(Wl, p); if(nrm != 1/N, bad++), if(nrm < (p-1)/N, bad++));
    wd = (lift(Mod(2, N << m)^(p + m - 1)) \ N);                     \\ binary digits b_p..b_{p+m-1} of 1/p^2, as an integer
    if(wd == 0, listput(win0, p));
    if((wd == 0) != (r == 0), bad++));
  print("  failures ", bad, ";  Wieferich ", Wl, ";  all-zero windows ", win0); }

print("--- (C) one real per scale: sum_{X/2<p<=X} x_p is an integer iff all p in (X/2,X] are Wieferich");
{ foreach([50, 200, 1200, 1500, 4000, 7100], X, my(P = primes([X\2 + 1, X]), s = sum(i = 1, #P, qp(2, P[i])/P[i]));
    printf("  X=%d: #primes %d, sum x_p mod 1 = %s (integer: %d), all Wieferich: %d\n", X, #P, if(denominator(s) == 1, 0, "non-integer"), denominator(s) == 1, #select(p -> !isW(p), P) == 0));
  \\ the CRT step: sum r_p/p in Z with 0 <= r_p < p forces all r_p = 0 (exhaustive over the 3*5*7 vectors)
  my(bad = 0); forvec(r = [[0,2],[0,4],[0,6]], if(denominator(r[1]/3 + r[2]/5 + r[3]/7) == 1 && r != [0,0,0], bad++));
  print("  CRT step, primes 3,5,7 exhaustive: failures ", bad); }

print("--- (Sh) mod-p shadow: Fourier coefficients of A_p and of the fake orbit H_d agree at multiples of p (NW p <= 29)");
{ my(bad = 0);
  forprime(p = 5, 29, my(N = p^2, d = znorder(Mod(2, p)), O = orbit(p), H = select(a -> a % p && Mod(a, N)^d == 1, [1..N-1]));
    if(#H != d, bad++);
    for(hh = 1, p-1, my(h = p*hh, m1 = sum(i = 1, #O, exp(2*Pi*I*h*O[i]/N))/#O, m2 = sum(i = 1, #H, exp(2*Pi*I*h*H[i]/N))/d,
        m3 = sum(g = 1, p-1, if(Mod(g, p)^d == 1, exp(2*Pi*I*hh*g/p), 0))/d);
      if(abs(m1 - m2) > 1e-25 || abs(m1 - m3) > 1e-25, bad++)));
  print("  failures ", bad); }

print("--- (Sh c) <2,3> mod p^2 is +p invariant iff (1+p) in it iff p is NW for 2 or for 3; 5 <= p < 300");
{ my(bad = 0, ex = List());
  forprime(p = 5, 300, my(N = p^2, fl = vector(N), st = List([1]), H, inv, nw);
    fl[1] = 1;   \\ fl[a] = 1 iff a in <2,3> mod N (index a, with a = N stored at index N never used)
    while(#st, my(a = st[#st]); listpop(st); foreach([2, 3], g, my(b = a*g % N); if(!fl[b], fl[b] = 1; listput(st, b))));
    H = select(a -> fl[a], [1..N-1]);
    inv = (vecsort(apply(a -> (a + p) % N, H)) == H);
    nw = (Mod(2, N)^(p-1) != 1) || (Mod(3, N)^(p-1) != 1);
    if(Mod(3, N)^(p-1) == 1, listput(ex, p));
    if(inv != nw || inv != (fl[1 + p] == 1), bad++));
  print("  failures ", bad, "  (base-3 Wieferich primes in range: ", ex, ")"); }

print("--- (Coll) x -> x^{p-1} maps (Z/p^2)^* onto 1+pZ/p^2 with fibres of size p-1 (so x_p is uniform for Haar lambda); p < 100");
{ my(bad = 0);
  forprime(p = 3, 100, my(N = p^2, c = vector(p)); for(a = 1, N-1, if(a % p, my(t = lift(Mod(a, N)^(p-1))); if((t - 1) % p, bad++, c[(t-1)/p + 1]++)));
    if(c != vector(p, i, p-1), bad++));
  print("  failures ", bad); }

print("--- (P) Pisot transfer: t_{p-1} = k + p q_p(|N|) mod p^2 on split primes p < 20000, p !| N disc");
pis = [["golden ratio", x^2 - x - 1], ["2+sqrt2", x^2 - 4*x + 2], ["1+sqrt3", x^2 - 2*x - 2], ["3+sqrt7", x^2 - 6*x + 2], ["plastic", x^3 - x - 1]];
{ for(i = 1, #pis, my(f = pis[i][2], k = poldegree(f), Nm = abs(polcoef(f, 0)), D = poldisc(f), C = matcompanion(f), cnt = 0, bad = 0, Wl = List());
    forprime(p = 3, 20000, if(Nm % p == 0 || D % p == 0, next); if(#polrootsmod(f, p) != k, next);
      cnt++; my(t = lift(trace(Mod(C, p^2)^(p-1))));
      if(t != (k + p*qp(Nm, p)) % p^2, bad++);
      if(Nm > 1 && qp(Nm, p) == 0, listput(Wl, p)));
    printf("  %-13s N=%d: split primes %d, failures %d, split primes with q_p(|N|)=0: %s\n", pis[i][1], Nm, cnt, bad, Wl)); }

print("--- (P') fractional parts {lambda^{p-1}/p^2} = {(k - eps_p)/p^2 + x_p(|N|)}; units: < (2k-1)/p^2; norm 2: >= 2/p^2 iff NW");
{ my(bad = 0, cnt = 0);
  for(i = 1, #pis, my(f = pis[i][2], k = poldegree(f), Nm = abs(polcoef(f, 0)), D = poldisc(f), Pl = concat(primes([3, 400]), [1093, 3511]));
    for(j = 1, #Pl, my(p = Pl[j]); if(Nm % p == 0 || D % p == 0 || #polrootsmod(f, p) != k, next);
      localprec(ceil((p-1)*log(20)/log(10)) + 60);   \\ resolves eps_p ~ theta^{p-1} below lambda^{p-1}: lambda/theta < 20 here
      my(rt = polroots(f), lam = vecmax(real(rt)), il = 0, eps, fr, pred, r = qp(Nm, p));
      for(m = 1, #rt, if(abs(rt[m] - lam) < 1e-10, il = m));
      eps = real(sum(m = 1, #rt, if(m == il, 0, rt[m]^(p-1))));
      fr = frac(lam^(p-1)/p^2); pred = frac((k - eps)/p^2 + r/p);
      cnt++;
      if(abs(fr - pred) > 10^(-30), bad++; print("  FAIL ", pis[i][1], " p=", p));
      if(Nm == 1 && !(fr < (2*k-1)/p^2), bad++);
      if(Nm == 2 && k == 2 && ((fr >= 2/p^2) != (r != 0)), bad++);
      if(Nm == 2 && r == 0, printf("  %s, p=%d: p^2*{lambda^{p-1}/p^2} = %.6f (< 2)\n", pis[i][1], p, p^2*fr))));
  print("  cases ", cnt, "  failures ", bad); }

print("--- (Q) cusp factorisation for s: s(x,K) = R(x,K) + s(x-r,x), r = K mod x; on random pairs and on (p^2, 2^{p-1}), p < 3000");
{ my(bad = 0, cnt = 0);
  for(i = 1, 3000, my(x = random(10^6) + 2, K = random(10^9) + 1); if(gcd(x, K) != 1 || K % x == 0, next); cnt++;
    if(ds(x, K) != (R12(x, K) + 3)/12 - 1/4 + ds(x - K % x, x), bad++));
  forprime(p = 3, 3000, my(x = p^2, K = 2^(p-1), h = lift(Mod(2, x)^(p-1))); cnt++;
    if(12*ds(x, K) != R12(x, K) - 12*ds(h, x), bad++);
    if(12*ds(x - h, x) != -(-2 + 2/x + if(h == 1, x - 1, 0)), bad++));
  print("  cases ", cnt, "  failures ", bad); }

print("--- (O) fake obstruction: K'' = 2^{p-1} mod M, = 1 mod p^2, |K''-2^{p-1}| <= M p^2/2; 11 <= p <= 61, p !| M <= 40, M p^2 <= 2^{p-1}");
{ my(bad = 0, cnt = 0, worst = 0.);
  forprime(p = 11, 61, my(x = p^2, K0 = 2^(p-1), nw = !isW(p));
    for(M = 1, 40, if(M % p == 0 || M*x > K0, next);
      my(c = lift(chinese(Mod(K0, M), Mod(1, x))), K2 = K0 + ((c - K0) % (M*x)));
      if(K2 - K0 > M*x/2, K2 -= M*x);
      cnt++;
      if(abs(K2 - K0) > M*x/2 || K2 % M != K0 % M || K2 % x != 1, bad++);
      if(12*ds(x, K2) != R12(x, K2) - (x-1)*(x-2)/x, bad++);
      if(12*ds(x, K2) != R12(x, K2) + 2 - 2/x - (x-1), bad++);
      if(12*ds(x, K0) != R12(x, K0) + 2 - 2/x - if(nw, 0, x-1), bad++);
      my(dR = abs(R12(x, K2) - R12(x, K0))); if(dR > M/2 + 3*x/K0, bad++); worst = max(worst, dR/(M/2 + 3.*x/K0))));
  print("  cases ", cnt, "  failures ", bad, "  max |dR|/(M/2+3p^2/2^{p-1}) = ", worst); }

print("--- (G) continued fraction of h_p/p^2: W iff [0;p^2]; NW => all partial quotients <= p+1; 5 <= p < 10^6");
{ my(bad = 0, Wl = List(), eq = List(), q1 = 0);
  forprime(p = 5, 10^6, my(N = p^2, h = lift(Mod(2, N)^(p-1)), c = contfrac(h/N), m = vecmax(c[2..#c]));
    if(h == 1, listput(Wl, p); if(c != [0, N], bad++); next);
    if(m > p + 1, bad++);
    if(m == p + 1, listput(eq, p));
    if(h == 1 + p, q1++; if(c != [0, p-1, p+1], bad++)));
  print("  failures ", bad, ";  Wieferich ", Wl, ";  NW primes with max partial quotient = p+1: ", eq, ";  q_p(2)=1 cases: ", q1);
  print("  p = 29: h = ", lift(Mod(2, 841)^28), ", CF = ", contfrac(lift(Mod(2, 841)^28)/841)); }

print("--- (K) Walum-type expansion and flat L-value weights S_j (numerical, digamma), p = 5, 7, 11");
{ foreach([5, 7, 11], p, my(k = p^2, n = p*(p-1), g = znprimroot(k), dl = vector(k), t = Mod(1, k), Lsq = vector(n), S = vector(p), err = 0.);
    for(e = 0, n-1, dl[lift(t)] = e; t *= g);
    for(m = 0, n-1, if(m % 2 == 0, next);    \\ chi_m(g^e) = e(m e / n); odd iff m odd
      my(L = -sum(a = 1, k-1, if(a % p, exp(2*Pi*I*m*dl[a]/n)*psi(a/k), 0))/k); Lsq[m+1] = abs(L)^2; S[m % p + 1] += abs(L)^2);
    my(Sj = Pi^2*(p-1)*(k-1)/(12*k), S0 = Pi^2*(p-1)^2*(p-2)/(12*k));
    for(h = 1, k-1, if(h % p == 0, next);
      my(tot = sum(m = 0, n-1, if(m % 2, (k^2/(k-p) + if(m % p == 0, p^2/(p-1), 0))*exp(2*Pi*I*m*dl[h]/n)*Lsq[m+1], 0))/(Pi^2*k));
      err = max(err, abs(tot - ds(h, k))));
    printf("  p=%d: max_h |expansion - s(h,p^2)| = %.1e;  |S_0 - pred| = %.1e;  max_{j!=0} |S_j - pred| = %.1e\n", p, err, abs(S[1] - S0), vecmax(vector(p-1, j, abs(S[j+1] - Sj))))); }

print("--- (D) base-p digits of 2^{p-1}: d_0 = 1, d_1 = q_p(2) mod p, zero run of length w_p - 1 then nonzero; 5 <= p < 3000, 1093, 3511");
{ my(bad = 0, cnt = 0);
  forprime(p = 5, 3000, my(v = Vecrev(digits(2^(p-1), p)), w = wpb(2, p)); cnt++;
    if(v[1] != 1 || v[2] != qp(2, p), bad++);
    for(j = 1, w-1, if(v[j+1] != 0, bad++)); if(v[w+1] == 0, bad++);
    if(#v != floor((p-1)*log(2)/log(p)) + 1 || w > #v - 1, bad++));
  print("  cases ", cnt, "  failures ", bad);
  foreach([1093, 3511], p, my(v = Vecrev(digits(2^(p-1), p)));
    print("  p=", p, ": length ", #v, " (L_p = ", #v - 1, "), lowest digits ", v[1..4], ", zero digits ", #select(z -> z == 0, v), ", w_p = ", wpb(2, p))); }

print("--- (D1b) d_1(a^n) = r (q_p(r) - n q_p(a)) mod p, r = a^n mod p; random a, n, p");
{ my(bad = 0);
  for(i = 1, 20000, my(p = prime(random(1200) + 3), a = random(10^6) + 2, n = random(500) + 1); if(a % p == 0, next);
    my(A = lift(Mod(a, p^2)^n), r = A % p, d1 = (A - r)/p);
    if(d1 != lift(Mod(r*(qp(r, p) - n*qp(a, p)), p)), bad++));
  print("  20000 cases, failures ", bad); }

print("--- (D1c) affine law d_1(2^{k(p-1)+j}) = d_1(2^j) + k r_j q_p(2) mod p; 5 <= p < 400, 0 <= k <= 5, 0 <= j < p-1; and k <= 5 at 1093, 3511");
{ my(bad = 0, cnt = 0, d1 = (e, p) -> my(A = lift(Mod(2, p^2)^e)); (A - A % p)/p);
  forprime(p = 5, 400, my(q = qp(2, p)); for(k = 0, 5, for(j = 0, p-2, cnt++;
    if(d1(k*(p-1) + j, p) != lift(Mod(d1(j, p) + k*(2^j % p)*q, p)), bad++))));
  foreach([1093, 3511], p, for(k = 1, 5, cnt++; if(d1(k*(p-1), p) != 0, bad++)));
  print("  cases ", cnt, "  failures ", bad); }

print("--- (Zinf) zeroless 2^{p-1} in base p, 5 <= p <= 60000; heuristic model sum_p (1-1/p)^{L_p-1}");
{ my(cnt = 0, zl = 0, totz = 0, mx = 0, mxp = 0, model = 0., pos1 = 0, top = 0);
  forprime(p = 5, 60000, my(v = Vecrev(digits(2^(p-1), p)), z = 0, L = #v - 1); cnt++;
    for(j = 2, #v, if(v[j] == 0, z++; if(j == 2, pos1++); if(j >= #v - 1, top++)));
    \\ positions: j = 2 is d_1; j >= #v-1 are the two top digits d_{L-1}, d_L (d_L != 0 anyway)
    if(z == 0, zl++); totz += z; if(z > mx, mx = z; mxp = p);
    model += (1 - 1./p)^(L - 1));
  printf("  primes %d, zeroless %d (model %.0f), total zero digits %d (zeros at position 1: %d, just below the top: %d), max %d at p=%d\n", cnt, zl, model, totz, pos1, top, mx, mxp); }

print("--- (Sc) scales: L_p and the Yu-type bound as read in [BK, (2.2)] (n = 1, A_1 = e, B = p-1)");
{ foreach([1093, 3511, 10007, 1000003], p,
    printf("  p=%d: L_p = %d;  (16e)^4 (log 2)^2 p log(p-1)/(log p)^2 = %.3e\n", p, floor((p-1)*log(2)/log(p)), (16*exp(1))^4*log(2)^2*p*log(p-1)/log(p)^2)); }

print("--- (Z1) w_p for p = P(2^l - 1): w_p <= l log2/log p < l (small l, from factorisations)");
{ my(bad = 0, cnt = 0);
  forprime(l = 3, 89, my(P = vecmax(factor(2^l - 1)[,1])); cnt++; if(znorder(Mod(2, P)) != l || valuation(2^l - 1, P) > l*log(2)/log(P), bad++));
  print("  primes l <= 89: cases ", cnt, " failures ", bad); }

printf("total wall time %.1f s\n", (getwalltime() - T0)/1000.);
quit;
