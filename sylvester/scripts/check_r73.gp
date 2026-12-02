\\ check_r73.gp -- checks for the round-73 additions (Fourier certificates, Dedekind sums, Iwasawa dictionary).
\\ Convention: w_p = v_p(2^{p-1}-1), q_p(a) = (a^{p-1}-1)/p.  Exact arithmetic throughout, except the values
\\ max|S_j| in (A5c), which are computed in floating point (realprecision 38) and only used away from ties.
default(parisizemax, 2^31); default(realprecision, 38);
wpb(a, p) = valuation(lift(Mod(a, p^8)^(p-1) - 1), p);       \\ v_p(a^{p-1}-1), capped at 8
qp(a, p) = lift(Mod((lift(Mod(a, p^2)^(p-1)) - 1)/p, p));    \\ q_p(a) mod p

\\ Dedekind sum: by the definition, and by reciprocity (Euclid).
dsdef(h, k) = sum(r = 1, k-1, my(b = frac(h*r/k)); if(b, (r/k - 1/2)*(b - 1/2), 0));
ds(h, k) = h = h % k; if(h == 0, 0, (h/k + k/h + 1/(h*k))/12 - 1/4 - ds(k, h));

print("--- (0) reciprocity implementation vs definition, k <= 70");
{ my(bad = 0, cnt = 0); for(k = 2, 70, for(h = 1, k-1, if(gcd(h, k) == 1, cnt++; if(ds(h, k) != dsdef(h, k), bad++))));
  print("  pairs ", cnt, "  failures ", bad); }

print("--- (1) Proposition: k = AB, B | A, h = 1 + A u, g = gcd(u, B):  12 k s(h,k) = (gA-1)(gA-2) - 3A(B-g)");
{ my(bad = 0, cnt = 0);
  for(A = 1, 60, fordiv(A, B, if(A*B < 2, next); for(u = 0, B-1, my(h = 1 + A*u, k = A*B, g = gcd(u, B));
    cnt++; if(12*k*ds(h, k) != (g*A-1)*(g*A-2) - 3*A*(B-g), bad++; print("  FAIL A=",A," B=",B," u=",u)))));
  print("  cases (A <= 60, all B | A, all u mod B; even A included) ", cnt, "  failures ", bad); }
{ my(bad = 0, cnt = 0);   \\ the same with the definition of s, small cases
  for(A = 1, 14, fordiv(A, B, if(A*B < 2, next); for(u = 0, B-1, my(h = 1 + A*u, k = A*B, g = gcd(u, B));
    cnt++; if(12*k*dsdef(h, k) != (g*A-1)*(g*A-2) - 3*A*(B-g), bad++))));
  print("  same, s(h,k) from the definition, A <= 14: cases ", cnt, "  failures ", bad); }

print("--- (1a) square case n^2 (A = B = n): 12 s(h, n^2) = g^2 - 3 + 2/n^2, all n <= 151");
{ my(bad = 0, cnt = 0, mono = 0);
  for(n = 2, 151, for(t = 0, n-1, my(h = 1 + n*t, g = gcd(t, n)); cnt++;
    if(12*ds(h, n^2) != g^2 - 3 + 2/n^2, bad++);
    if((g*n-1)*(g*n-2) - 3*n*(n-g) != g^2*n^2 - 3*n^2 + 2, bad++)));
  print("  cases ", cnt, "  failures ", bad); }

print("--- (1b) prime-power case: J >= 2, h = 1 + p^{J-1} u, p !| u: 12 p^J s(h,p^J) = (N-1)(N-2) - 3(p-1)N, N = p^{J-1}");
{ my(bad = 0, cnt = 0);
  forprime(p = 2, 31, for(J = 2, 4, my(N = p^(J-1)); if(p^J > 10^5, next); for(u = 1, p-1,
    cnt++; if(12*p^J*ds(1 + N*u, p^J) != (N-1)*(N-2) - 3*(p-1)*N, bad++))));
  print("  cases ", cnt, "  failures ", bad); }

print("--- (2) Wieferich indicator: 12 s(2^{p-1}, p^2) = -2 + 2/p^2 + [W_p](p^2-1), odd p < 10^6");
{ my(bad = 0, W = List(), cnt = 0);
  forprime(p = 3, 10^6, my(h = lift(Mod(2, p^2)^(p-1)), w = (h == 1)); cnt++;
    if(w, listput(W, p)); if(12*ds(h, p^2) != -2 + 2/p^2 + w*(p^2-1), bad++));
  print("  primes ", cnt, "  failures ", bad, "  Wieferich: ", W); }

print("--- (2a) cross-modulus form and Rademacher Phi, odd p < 1200 (exact 2^{p-1})");
{ my(bad = 0, cnt = 0);
  forprime(p = 3, 1200, my(c = p^2, d = 2^(p-1), w = (Mod(2, p^2)^(p-1) == 1), a = lift(Mod(d, c)^-1)); cnt++;
    if(12*ds(c, d) != d/c + c/d + 1/(c*d) - 1 - 2/c - w*(c-1), bad++);
    \\ gamma = [a, b; c, d] in SL_2(Z), Phi(gamma) = (a+d)/c - 12 s(d,c) for c > 0
    if((a*d - 1) % c != 0, bad++);
    if((a+d)/c - 12*ds(d, c) != (a+d)/c + 2 - 2/c - w*(c-1), bad++));
  print("  primes ", cnt, "  failures ", bad); }

print("--- (2b) one Dedekind sum per scale: n_X = prod_{3<=p<=X} p, E = lcm ord_p 2, g_X from s(2^E, n_X^2)");
{ foreach([50, 200, 1200, 1500], X, my(nX = 1, E = 1, gdir = 1, ok = 1);
    forprime(p = 3, X, nX *= p; E = lcm(E, znorder(Mod(2, p))));
    forprime(p = 3, X, if(Mod(2, p^2)^E == 1, gdir *= p));
    my(h = lift(Mod(2, nX^2)^E), s = ds(h, nX^2), g2 = 12*s + 3 - 2/nX^2, g = sqrtint(g2));
    if(g^2 != g2 || g != gdir, ok = 0);
    \\ on (X/2, X]: p | g_X iff p Wieferich
    forprime(p = X\2 + 1, X, if((g % p == 0) != (wpb(2, p) >= 2), ok = 0));
    print("  X=", X, ": log10 n_X^2 = ", round(log(nX^2)/log(10)), ", g_X = ", factor(g), ", consistent: ", ok)); }

print("--- (3) localisation at J = 1: s(2,p) = (p-1)(p-5)/(24p); q_p(b+p) = q_p(b) - 1/b mod p");
{ my(bad = 0, bad2 = 0);
  forprime(p = 3, 3000, if(ds(2, p) != (p-1)*(p-5)/(24*p), bad++));
  forprime(p = 3, 400, for(b = 1, p-1, if(Mod(qp(b+p, p) - qp(b, p), p) != -Mod(b, p)^-1, bad2++)));
  print("  s(2,p): failures ", bad, ";  q_p(b+p): failures ", bad2); }

print("--- (A5) Fourier certificates");
\\ (a) Parseval: sum_{j=0}^{p-1} |S_j|^2 = p sum_r c_r^2  (exact, in Q(zeta_p) via the c_r), random weights, small p
{ my(bad = 0); setrand(73);
  forprime(p = 3, 23, for(t = 1, 5, my(c = vector(p, r, 0), wts = vector(p^2, a, if(a % p, random(10), 0)));
    for(a = 1, p^2-1, if(a % p, c[qp(a, p) + 1] += wts[a]));
    my(z = Mod(x, polcyclo(p, x)), L = sum(j = 0, p-1, my(S = sum(r = 0, p-1, c[r+1]*z^(j*r)));
       lift(S*subst(lift(S), x, x^(p-1)) % polcyclo(p, x))));   \\ S * conj(S)
    if(L != p*sum(r = 1, p, c[r]^2), bad++)));
  print("  (a) Parseval identity, p <= 23, random weights: failures ", bad); }
\\ (b,c) intervals A = [1,X], X < p/2: m(X) = #{0<=k<ord_p 2 : 2^k mod p^2 <= X}; certificate X/p + (p-1)B/p < m.
\\ Parseval floor B^2 >= X(p-X)/(p-1) excludes certification exactly when X(p-X)/(p-1) >= (p m/(p-1) - X/(p-1))^2.
cert(p) = {
  my(d = znorder(Mod(2, p)), P2 = vector(d, k, lift(Mod(2, p^2)^(k-1))), cand = List(), certified = List(), excl = 0);
  for(X = 2, (p-1)\2, my(m = sum(k = 1, d, P2[k] <= X), thr = (p*m - X)/(p-1));
    if(X*(p-X)/(p-1) >= thr^2, excl++, listput(cand, [X, m, thr])));
  my(zeta = vector(p, r, exp(2*Pi*I*(r-1)/p)), Q = vector((p-1)\2, a, qp(a, p)));
  foreach(cand, C, my(X = C[1], thr = C[3], B = 0);
    for(j = 1, p-1, B = max(B, abs(sum(a = 1, X, zeta[(j*Q[a]) % p + 1]))));
    if(B < thr - 1e-20, listput(certified, X)));
  [excl, #cand, Vec(certified)];
}
{ foreach([1009, 1093, 2003, 3511], p, my(R = cert(p));
    print("  (b,c) p=", p, " w_p=", wpb(2, p), ": X in [2,(p-1)/2] excluded by Parseval: ", R[1],
          ", tested numerically: ", R[2], ", certified X: ", R[3])); }

print("--- (A1a) s_p = log<2>/log(1+p): v_p(s_p) = w_p - 1 and s_p = -q_p(2) mod p, odd p < 4000");
{ my(bad = 0, cnt = 0);
  forprime(p = 3, 4000, my(K = 6, t = 2 + O(p^K), om = teichmuller(t), s = log(t/om)/log(1 + p + O(p^K))); cnt++;
    if(valuation(s, p) != wpb(2, p) - 1, bad++);
    if(Mod(truncate(s), p) != -qp(2, p), bad++));
  print("  primes ", cnt, "  failures ", bad); }

print("--- (A1b) h(T) = ((1+T)^{s_p}-1)/T: first unit coefficient binom(s_p,k) at k = p^{w_p-1}");
{ my(bad = 0);
  forprime(p = 3, 4000, my(K = 6, t = 2 + O(p^K), S = truncate(log(t/teichmuller(t))/log(1 + p + O(p^K))), w = wpb(2, p), k0 = 0);
    for(k = 1, p, if(binomial(S, k) % p, k0 = k; break));
    if(k0 != p^(w-1), bad++; print("  FAIL p=", p)));
  print("  odd p < 4000: failures ", bad, " (k0 = 1093 at p = 1093, 3511 at p = 3511 included)"); }

print("--- (A1c) Lerch-Stickelberger: sum_{a<p} floor(ca/p) omega(a)^{-1} = (c - omega(c)) B_{1,omega^{-1}}, mod p^6");
lerch(c, p) = {
  my(K = 6, R = p^K, T = vector(p-1, a, Mod(a, R)^(p^(K-1))), L, B, oc);
  L = sum(a = 1, p-1, (c*a\p) * T[a]^-1);
  B = sum(a = 1, p-1, a * T[a]^-1);                 \\ = p B_{1,omega^{-1}} (exact in Z_p, mod p^6)
  oc = Mod(c, R)^(p^(K-1));
  [p*L == (c - oc)*B, valuation(lift(L), p), valuation(lift(B + 1), p) >= 1];
}
{ my(bad = 0, cnt = 0);
  forprime(p = 5, 700, foreach([2, 3, 5], c, if(c % p == 0, next); my(R = lerch(c, p)); cnt++;
    if(!R[1] || !R[3], bad++); if(R[2] != min(wpb(c, p), 6) - 1, bad++)));
  foreach([1093, 3511], p, my(R = lerch(2, p)); cnt++; if(!R[1] || !R[3] || R[2] != 1, bad++);
    print("  p=", p, ": identity ", R[1], ", valuation ", R[2]));
  print("  cases (5 <= p < 700, c = 2,3,5; and p = 1093, 3511, c = 2) ", cnt, "  failures ", bad); }

print("--- (A1f) pole index: (2^{2-p} - 2) B_{p-1} = 2 q_p(2) mod p, 5 <= p <= 1100");
{ my(bad = 0); forprime(p = 5, 1100, my(v = (2^(2-p) - 2)*bernfrac(p-1));
    if(Mod(v, p) != 2*qp(2, p), bad++));
  print("  failures ", bad); }

print("--- (A3) D_1(alpha) = sum_eta t_1(alpha eta) eta^{p-2} = abar (W_p + q_p(alpha)) mod p; D_0(1) = -1 mod p");
{ my(bad = 0, cnt = 0, bad0 = 0); setrand(731);
  forprime(p = 5, 1200, my(M = p^3, T = vector(p-1, b, lift(teichmuller(b + O(p^3)))), W = (((p-1)! + 1)/p) % p,
      al = concat([1, 2, 3, 4, 5, 6, 7], vector(3, i, my(z); until(z % p, z = random(M)); z)));
    if(Mod(sum(b = 1, p-1, (T[b] % p) * T[b]^(p-2)), p) != -1, bad0++);
    if(Mod(sum(c = 1, p-1, qp(c, p)), p) != W, bad0++);           \\ Lerch: sum q_p(c) = W_p mod p
    foreach(al, a, if(a % p == 0, next); cnt++;
      my(D = sum(b = 1, p-1, ((((a*T[b]) % M) \ p) % p) * T[b]^(p-2)),
         qa = lift(Mod((lift(Mod(a, p^2)^(p-1)) - 1)/p, p)));
      if(Mod(D - a*(W + qa), p) != 0, bad++)));
  print("  5 <= p <= 1200, alpha in {1..7} and 3 random units mod p^3: cases ", cnt, " failures ", bad,
        "; D_0(1) and Lerch sum: failures ", bad0); }

print("--- (A6) {f_2(p^2)} = {q_p(2)/p}; p^2 is a base-2 pseudoprime iff p is Wieferich");
{ my(bad = 0, ps = List());
  forprime(p = 3, 10^5, my(q = qp(2, p), f = lift(Mod(2, p^2)^(p^2 - 1)));
    if(f != 1 + p*q, bad++); if(f == 1, listput(ps, p)));
  print("  odd p < 10^5: failures ", bad, ", p with p^2 pseudoprime: ", ps); }
