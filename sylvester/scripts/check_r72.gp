\\ check_r72.gp -- checks for Section "What a proof would need" (round 72).
\\ Convention: w_p = v_p(2^{p-1}-1).  Exact arithmetic except Faltings heights (60 digits).
default(parisizemax, 2^31); default(realprecision, 60);
wp(p) = valuation(2^znorder(Mod(2,p)) - 1, p);   \\ = v_p(2^{p-1}-1) by LTE

\\ factorisations of Phi_d(2), d <= 240 (hence of 2^n-1 and 2^n+1 for n <= 120)
DM = 240; FC = vector(DM, d, factor(polcyclo(d, 2)));
facM(n) = { my(P = Map()); fordiv(n, d, my(F = FC[d]); for(i = 1, #F~,
  my(p = F[i,1], e = F[i,2], o); if(mapisdefined(P, p, &o), mapput(P, p, o+e), mapput(P, p, e)))); P; }
mapkeys(P) = if(#P, Mat(P)[,1]~, []);
radM(n) = my(P = facM(n)); factorback(mapkeys(P));

print("--- (1) Theorem D: v_r(2 - omega_r) = w_r for odd primes r < 30000");
{ my(bad = 0, cnt = 0);
  forprime(r = 3, 30000, my(w = wp(r), K = w + 3, om = Mod(2, r^K)^(r^(K-1)));
    cnt++; if(valuation(lift(2 - om), r) != w, bad++; print("  FAIL r=", r)));
  print("  primes: ", cnt, "  failures: ", bad); }

print("--- (1b) dichotomy min(v F(2), w) = min(v F(omega), w); r = 1093, 3511");
KD = 6;
vrK(z, r) = my(t = lift(z)); if(t == 0, KD, valuation(t, r));
qbz(n, k, PV) = my(P = PV[1]^0); for(e = 2, n, my(c = n\e - k\e - (n-k)\e); if(c, P *= PV[e]^c)); P;
dich(r) = {
  my(w = wp(r), R = r^KD, om = Mod(2, R)^(r^(KD-1)), two = Mod(2, R), d = znorder(Mod(2, r)), viol = 0, hit = 0, cnt = 0, cq = 0, vq = 0);
  setrand(r);
  for(t = 1, 3000, my(F = Pol(vector(1 + random(40), i, random(2*r^3) - r^3)));
    if(random(2), F *= (x - lift(om))^(1 + random(3)));
    my(a = vrK(subst(F, x, two), r), b = vrK(subst(F, x, om), r)); cnt++;
    if(min(a, w) != min(b, w), viol++); if(a == w - 1 && b != w - 1, hit++));
  my(P2 = vector(2*d, e, subst(polcyclo(e), 'x, two)), PO = vector(2*d, e, subst(polcyclo(e), 'x, om)));
  foreach([d, 2*d], n, for(k = 1, n - 1, 
    my(a = vrK(qbz(n, k, P2), r), b = vrK(qbz(n, k, PO), r)); cq++; if(min(a, w) != min(b, w), vq++)));
  print("  r=", r, " w=", w, ": random polys ", cnt, ", violations ", viol, ", v=w-1 at 2 without v=w-1 at omega ", hit,
        "; q-binomials [n,k], n in {d,2d}, all k: ", cq, ", violations ", vq);
}
dich(1093); dich(3511);

print("--- (2) horizontal Wronskian: v_p(n 2^{n-1}) = v_p(M_n) - w_p, odd p | M_n, n <= 120");
{ my(bad = 0, cnt = 0);
  for(n = 2, 120, my(P = facM(n)); foreach(mapkeys(P), p, cnt++;
    if(valuation(n * 2^(n-1), p) != mapget(P, p) - wp(p), bad++; print("  FAIL ", n, " ", p))));
  print("  pairs ", cnt, "  failures ", bad);
  print("  n=364, p=1093: v_p(M)=", valuation(2^364-1, 1093), " v_p(W)=", valuation(364*2^363, 1093), " w=", wp(1093)); }

print("--- (3) Example: F_m(a) = (a^{m+1}-a)/B_m, B_m = prod_{(r-1)|m} r");
Bm(m) = my(P = 1); fordiv(m, e, if(isprime(e + 1), P *= e + 1)); P;
{ my(bad = 0);
  for(m = 1, 80, my(B = Bm(m)); for(a = -30, 30, if((a^(m+1) - a) % B, bad++)));
  print("  integer-valued (m<=80, |a|<=30): failures ", bad);
  \\ exact digit loss at every r with (r-1)|m, r !| m, for a = 2
  my(bad2 = 0, c2 = 0);
  for(m = 2, 400, my(W = (2^(m+1) - 2) / Bm(m)); fordiv(m, e, my(r = e + 1);
    if(r > 2 && isprime(r) && m % r, c2++; if(valuation(W, r) != wp(r) - 1, bad2++))));
  print("  v_r(F_m(2)) = w_r - 1 for (r-1)|m, r!|m, m<=400: cases ", c2, ", failures ", bad2);
  foreach([[1093, 364], [3511, 1755]], T, my(r = T[1], d = T[2], m = r - 1, W = (2^(m+1) - 2) / Bm(m));
    print("  r=", r, ": v_r(F_m(2))=", valuation(W, r), "  log2 F_m(2)=", round(log(W)/log(2)),
          "  lower bound m - tau(m)log2(m+1)=", round(m - numdiv(m)*log(m+1)/log(2)), "  phi(d)/2+1=", eulerphi(d)/2 + 1));
  my(small = List());
  for(d = 3, 2000, my(best = 10^9); forstep(m = d, max(30000, 10*d), d, best = min(best, m - log(Bm(m))/log(2)));
    if(best <= eulerphi(d)/2 + 1, listput(small, d)));
  print("  d in [3,2000] with min over multiples m of d, m<=max(30000,10d), of (m - log2 B_m) <= phi(d)/2+1: ", small);
  print("  (for m > 30000: tau(m) <= 2 sqrt(m) gives m - log2 B_m > m/2 > 10d)"); }

print("--- (4) Frey curve T_n: y^2 = x(x+1)(x+2^n)");
{ my(bad = 0);
  for(n = 5, 64, my(M = 2^n - 1, E = ellinit([0, 2^n + 1, 0, 2^n, 0]), g = ellglobalred(E), D = ellminimaldisc(E),
      rM = factorback(factor(M)[,1]));
    if(g[1] != 2*rM || abs(D) != 2^(2*n-8)*M^2 || vecmax(g[4][,2]) != 1, bad++; print("  FAIL n=", n, " ", g[1], " ", D)));
  print("  5<=n<=64: N = 2 rad M_n, |Delta_min| = 2^{2n-8} M_n^2, semistable: failures ", bad);
  print("  n=4: N=", ellglobalred(ellinit([0,17,0,16,0]))[1], " (not of the form; n>=5 needed)"); }

print("--- (4b) isogeny classes, 5<=n<=40: |Delta_min| of members as (v2, odd part = M^k?)");
{ my(bad = 0);
  for(n = 5, 40, my(M = 2^n - 1, E = ellminimalmodel(ellinit([0, 2^n + 1, 0, 2^n, 0])), L = ellisomat(E)[1], S = [], h = [], mx = 0);
    for(i = 1, #L, my(F = ellminimalmodel(ellinit(L[i][1])), D = abs(ellminimaldisc(F)), v = valuation(D, 2), o = D >> v, k = 0);
      while(o % M == 0, o /= M; k++); S = concat(S, [[v, if(o == 1, k, -1)]]); h = concat(h, -log(F.area)/2);
      mx = max(mx, 2*log(D)/log(M)));
    my(need = [[n-4, 1], [2*n-8, 2], [4*n-16, 1], [n-4, 4]]);
    for(j = 1, 4, if(!setsearch(Set(S), need[j]), bad++; print("  missing ", need[j], " n=", n)));
    if(n <= 12 || n == 40, print("  n=", n, " #class=", #L, " members [v2, k] (k=-1: odd part not a power of M): ", S,
       "  max 2log|D|/log M = ", round(mx*1000)/1000., "  max |h_i-h_1| = ", round(vecmax(apply(abs, h - vector(#h, i, h[1])))*1000)/1000.)));
  print("  the four members 2^{n-4}M, 2^{2n-8}M^2, 2^{4n-16}M, 2^{n-4}M^4 present for all n: failures ", bad);
  print("  (1/2)log 8 = ", log(8)/2); }

print("--- (5) Faltings height h(T_n) = -1/2 log(area) vs (n/2)log2 - 1/2 log((n+4)log2) + 1/2 log(pi) - log(2 pi)");
{ my(mxd = 0);
  for(n = 5, 80, my(E = ellminimalmodel(ellinit([0, 2^n + 1, 0, 2^n, 0])), h = -log(E.area)/2,
      pr = n/2*log(2) - log((n+4)*log(2))/2 + log(Pi)/2 - log(2*Pi));
    mxd = max(mxd, abs(h - pr)); if(n % 15 == 5, print("  n=", n, " h=", h*1.0, " diff=", (h - pr)*1.0)));
  print("  max |diff|, 5<=n<=80: ", mxd*1.0); }

print("--- (6) modular degree, 5<=n<=18: log deg - 2h - log N");
{ for(n = 5, 18, my(E = ellminimalmodel(ellinit([0, 2^n + 1, 0, 2^n, 0])), N = ellglobalred(E)[1], md = ellmoddegree(E), h = -log(E.area)/2);
    print("  n=", n, " N=", N, " deg=", md, "  log deg - 2h - log N = ", round((log(md) - 2*h - log(N))*1000)/1000.)); }

print("--- (7) necklace (big Witt) coordinates y_k of [2^n]-[1]: y_k = (1/k) sum_{e|k} mu(k/e)(2^{ne}-1)");
yk(n, k) = my(s = sumdiv(k, e, moebius(k/e)*(2^(n*e) - 1))); if(s % k, error("nonint")); s / k;
{ my(bad = 0, cnt = 0);
  for(n = 2, 60, my(P = facM(n)); foreach(mapkeys(P), p, for(j = 1, 2, if(p^j > 600, break);
      cnt++; if(valuation(yk(n, p^j), p) != mapget(P, p) - 1, bad++))));
  print("  v_p(y_{p^j}) = v_p(M_n) - 1 (n<=60, j<=2, p^j<=600): cases ", cnt, " failures ", bad);
  print("  y_p = 2^n q_p(2^n): ", yk(13, 8191) == 2^13*((2^13)^8190 - 1)/8191);
  my(y = yk(364, 1093)); print("  n=364: v_1093(M)=2, v_1093(y_1093)=", valuation(y, 1093), " log10|y_1093| = ", round(log(y)/log(10))); }

print("--- (8) etale orbit: v_p(M_n) = w_p + v_p(n); Smirnov sum for q = 2^n (n<=120)");
{ my(bad = 0, mxs = 0, arg = 0);
  for(n = 2, 120, my(P = facM(n), D = n*log(2), r1 = 0., r1b = 0., r2 = 0.);
    foreach(mapkeys(P), p, my(v = mapget(P, p)); if(v != wp(p) + valuation(n, p), bad++);
      r1 += (v - 1)*log(p); r1b += (wp(p) - 1)*log(p) + valuation(n, p)*log(p));
    my(Q = facM(2*n)); foreach(mapkeys(Q), p, if(p > 2 && (2^n - 1) % p, r2 += (mapget(Q, p) - 1)*log(p)));
    my(S = ((n - 1)*log(2) + (D - 1) + r1 + r2)/D);
    if(abs(r1 - r1b) > 1e-30, bad++);
    if(S > mxs, mxs = S; arg = n));
  print("  failures ", bad, "; max sum delta = ", mxs, " at n=", arg); }

print("--- (9) rung 1: rad M_n >= n^{tau(n)/2}/6; quality log M/log rad M (n<=120)");
{ my(bad = 0, mq = 0, aq = 0);
  for(n = 2, 120, my(r = radM(n)); if(r * 6 < n^(numdiv(n)/2), bad++);
    my(q = log(2^n - 1)/log(r)); if(q > mq, mq = q; aq = n));
  print("  failures ", bad, "; max quality ", mq, " at n=", aq);
  \\ primorial n: rad M_n >= n^{tau/2}/6
  foreach([30, 210, 2310, 30030], n, print("  n=", n, " tau=", numdiv(n), " log2(n^{tau/2}/6)=", round(numdiv(n)/2*log(n)/log(2) - log(6)/log(2)))); }

print("--- (10) isogeny class sizes of T_n, 5<=n<=40 (odd n / even n)");
{ my(o = Set(), e = Set()); for(n = 5, 40, my(s = #ellisomat(ellminimalmodel(ellinit([0, 2^n+1, 0, 2^n, 0])))[1]);
    if(n % 2, o = setunion(o, [s]), e = setunion(e, [s]))); print("  odd n: ", o, "  even n: ", e); }
