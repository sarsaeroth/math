# Rigorous Arb certificate of V_k (k-seed rounding scheme) by recursive 1-D Gaussian-convolution tables.
#
# Scheme (params.json): om1 = exp(-(eps z - mu1)^2/(2 s1^2)), L2 = d1 eps + d2 z + d3 eta1 om1 + b1 w1,
#   for r = 2..k-1: om_r = exp(-L_r^2/(2 h_r^2)), c_r = L_r + a_r eta_r om_r, and (r <= k-2) L_{r+1} = c_r + b_r w_r,
#   F = 2Phi((c_{k-1} + b_{k-1} w_{k-1})/tau) - 1,  w_r = sqrt(v_r) u_r, u_r iid N(0,1), v_r = E om_r^2.
#   Write c_1 = d1 eps + d2 z + d3 eta1 om1, so L_{j+1} = c_j + sig_j u_j with sig_j = b_j sqrt(v_j) (j = 1..k-2).
#   The last noise is averaged in closed form: S = sqrt(tau^2 + b_{k-1}^2 v_{k-1}), E F = 2Phi(c_{k-1}/S) - 1.
# V_k = E[eps F] E[dF/dz] + sum_{r=1}^{k-1} E[eta_r om_r F] E[dF/dw_r]   (dF/dz, dF/dw_r total; Stein).
#
# Reduction (exact).  For a "chain" Q, the conditional expectation given L_{j+1} (and the past) is a function
# f^Q_{j+1}(L) of one real variable; its Gaussian convolution T^Q_j(c) = E_U f^Q_{j+1}(c + sig_j U) is tabulated
# on the real c-range reachable at level j; f^Q_j(L) = avg_eta m(L,eta) T^Q_j(L + a_j eta om_j(L)).
#   chain X  : start f_{k-1} = avg_eta (2Phi(M/S)-1), M = L + a eta om(L)            (F)
#   chain DX : start f_{k-1} = d/dL of the above; m = 1 + a_j eta om_j'(L)           (dF/dL, total)
#   chain W  : start f_{k-1} = avg_eta 2 b_{k-1} phi(M/S)/S                          (dF/dw_{k-1})
#   chain O{k-1}: start f_{k-1} = avg_eta eta om(L) (2Phi(M/S)-1)                    (eta_{k-1} om_{k-1} F)
#   chain O{r} (2<=r<=k-2): start f_r = avg_eta eta om_r(L) T^X_r(c_r)              (eta_r om_r F)
#   chain P{r} (2<=r<=k-2): start f_r = avg_eta T^DX_r(c_r); E dF/dw_r = b_r E T^P{r}_1  (Stein: E[u g(c+sig u)] = sig E g')
#   chain V{r} (2<=r<=k-1): top table closed form T_{r-1}(c) = exp(-c^2/(h_r^2+2 sig_{r-1}^2))/sqrt(1+2 sig_{r-1}^2/h_r^2)
# Final (z-level): E[...] = E_z avg_{eps,eta1} factor * T^Q_1(c_1):  eps*X, z*X, eta1 om1*X, b1*DX, O{r}, b_r*P{r}, W, V{r}.
#
# Rigour.  (1) Every 1-D integral over [-R,R] is an adaptive Gauss-Legendre sum with Arb nodes/weights and the explicit
#   bound |I - Q_n| <= hl * 64/(15 (rho^2-1) rho^(2(n-1))) * sup_{ellipse} |g|  (Trefethen ATAP Thm 19.3), the sup taken
#   by Arb over a rectangle covering the upper half of the Bernstein ellipse (integrands are real-analytic, so |g| is
#   conjugation symmetric).  The tail |u|>R adds sup_R|f| * P(|U|>R).
# (2) T^Q_j is entire: T(x+iy) = int f(sig t) phi(t - (x+iy)/sig) dt, so |T(x+iy)| <= sup_R|f| exp(y^2/(2 sig^2)).
#   This gives the off-axis bounds in (1) and the Chebyshev interpolation error (ATAP Thm 8.2)
#   |T - p| <= 4 M rho^-n/(rho-1), M = sup_R|f| exp(B^2/(2 sig^2)), on each piece (degree NDEG, 2nd-kind points).
# (3) sup_R|f| propagates exactly: sup|T| <= sup|f|; m-factors bounded by 1 + |a| e^{-1/2}/h.
# (4) Interpolant: p~ interpolates the midpoints of the node enclosures; |p - p~| <= Lebesgue const * max node radius.
#   Evaluation: exact midpoint coefficients by Clenshaw + sum of coefficient radii (|T_k| <= 1) + that Lebesgue term.
import sys, json, math, time, os
import multiprocessing
Pool = multiprocessing.get_context("fork").Pool      # workers inherit the tables built so far
from flint import arb, acb, ctx
ctx.prec = 80
HERE = os.path.dirname(os.path.abspath(sys.argv[0] if __name__ == '__main__' else __file__))
P = json.load(open(os.path.join(HERE, 'params.json')))
K = P['k']
A = lambda s: arb(s)
mu1, s1, d1, d2, d3 = [A(P[x]) for x in ('mu1', 's1', 'd1', 'd2', 'd3')]
bb = {int(r): A(x) for r, x in P['b'].items()}       # b_1 = d4, ..., b_{k-1}
hh = {int(r): A(x) for r, x in P['h'].items()}       # h_2..h_{k-1}
aa = {int(r): A(x) for r, x in P['a'].items()}       # a_2..a_{k-1}
tau = A(P['tau'])
R = 8; NQ = 16; NDEG = 24; WPC = arb("0.25"); HLI = WPC * 33 / 64; TOL = 1e-14
NPROC = int(os.environ.get('NPROC', '16'))
SQ2, SQ2PI = arb(2).sqrt(), (2 * arb.pi()).sqrt()
def phi(x): return (-x * x / 2).exp() / SQ2PI
MASS1 = float((2 * (1 + (arb(-R) / SQ2).erf()) / 2).upper()) * 1.0001      # P(|U| > R)
TAILZ = float((2 * phi(arb(R))).upper()) * 1.0001                          # E[|Z|; |Z| > R]
GL = [arb.legendre_p_root(NQ, i, weight=True) for i in range(NQ)]
def Erho(rho): return 64 / (15 * (rho * rho - 1) * rho ** (2 * (NQ - 1)))
E12 = float(arb(-0.5).exp().upper())
def om(r, L): return (-L * L / (2 * hh[r] * hh[r])).exp()
def om1(e, z): return (-(e * z - mu1) ** 2 / (2 * s1 ** 2)).exp()
def zero(cplx): return acb(0) if cplx else arb(0)
# ---------------------------------------------------------------- tables
class Table:
    def __init__(s, d): s.__dict__.update(d)
    def setup(s):
        s.c0 = arb(s.C0s); s.mids = [[arb(x) for x in co] for co in s.coefs]; s.sig_lo = arb(s.sig_lo_s)
    def ev(s, c):                     # c real arb -> enclosure of T(c)
        p = int(math.floor((float(c.mid()) - float(s.c0.mid())) / 0.25))
        ctr = s.c0 + (p + arb("0.5")) * WPC; t = (c - ctr) / HLI
        if not (0 <= p < len(s.mids)) or not (t.abs_upper() <= 1):
            raise ValueError(f"table {s.name} level {s.level}: c={c} outside range")
        a = s.mids[p]; b1 = arb(0); b2 = arb(0)
        for k in range(NDEG, 0, -1): b1, b2 = a[k] + 2 * t * b1 - b2, b1
        return a[0] + t * b1 - b2 + arb(0, s.radsum[p] + s.delta)
    def bound(s, c):                  # c acb ball -> disk containing T(c)
        y = arb(c.imag.abs_upper()); r = float((s.sup * (y * y / (2 * s.sig_lo * s.sig_lo)).exp()).upper())
        return acb(arb(0, r), arb(0, r))
TABLES = {}                           # (chain, level) -> Table
ST = {}                               # global state: v, sig, S
def Tval(chain, j, c, cplx):
    if chain.startswith('V') and int(chain[1:]) - 1 == j:      # closed-form top table of V{r}
        r = int(chain[1:]); sg = ST['sig'][j]
        return (-c * c / (hh[r] ** 2 + 2 * sg * sg)).exp() / (1 + 2 * sg * sg / hh[r] ** 2).sqrt()
    t = TABLES[(chain, j)]
    if cplx: return t.bound(c)
    return t.ev(c)
def start_level(chain):
    if chain in ('X', 'DX', 'W', f'O{K-1}'): return K - 1
    return int(chain[1:])          # O{r}, P{r}: start level r ; V{r}: top table at r-1 (closed form)
def f_level(chain, j, L, cplx):
    """f^chain_j(L): conditional expectation given L_j = L (j >= 2)."""
    s = start_level(chain)
    if chain[0] == 'V' and j == s:                 # om_r(L)^2 (not needed: V uses closed-form table at r-1)
        raise RuntimeError
    o = om(j, L); a = aa[j]; acc = zero(cplx)
    if j == K - 1 and j == s:                      # closed-form last-noise average
        Sv = ST['S']
        for e in (1, -1):
            M = L + e * a * o
            if chain == 'X': acc += (M / (Sv * SQ2)).erf()
            elif chain == 'DX': acc += 2 * phi(M / Sv) / Sv * (1 - e * a * L / hh[j] ** 2 * o)
            elif chain == 'W': acc += 2 * bb[j] * phi(M / Sv) / Sv
            else: acc += e * o * (M / (Sv * SQ2)).erf()
        return acc / 2
    for e in (1, -1):
        cc = L + e * a * o
        if j == s and chain[0] == 'O': acc += e * o * Tval('X', j, cc, cplx)
        elif j == s and chain[0] == 'P': acc += Tval('DX', j, cc, cplx)
        elif chain == 'DX': acc += (1 - e * a * L / hh[j] ** 2 * o) * Tval('DX', j, cc, cplx)
        else: acc += Tval(chain, j, cc, cplx)
    return acc / 2
def sup_level(chain, j):
    s = start_level(chain)
    if j == K - 1 and j == s:
        p0 = float((2 / SQ2PI / ST['S']).upper())
        return {'X': 1.0, 'DX': p0 * (1 + float((abs(aa[j]) * E12 / hh[j]).upper())), 'W': float(bb[j].upper()) * p0}.get(chain, 1.0) * 1.000001
    if chain[0] == 'O' and j == s: return TABLES[('X', j)].sup
    if chain[0] == 'P' and j == s: return TABLES[('DX', j)].sup
    if chain[0] == 'V' and j == s - 1 + 1 and False: pass
    if chain == 'DX': return TABLES[('DX', j)].sup * (1 + float((abs(aa[j]) * E12 / hh[j]).upper())) * 1.000001
    if chain[0] == 'V' and j == int(chain[1:]) - 1: return 1.0
    return TABLES[(chain, j)].sup
# ---------------------------------------------------------------- adaptive 1-D Gauss-Legendre with explicit bounds
BS = [0.04, 0.08, 0.15, 0.25, 0.4, 0.6]
KX, KY = 6, 2
def integrate(gfun, nout, lo=-R, hi=R, tol=TOL):
    """gfun(x, cplx) -> list of nout values (x arb if real, acb if complex). Returns (enclosures, total err)."""
    stack = [(arb(lo) + i, arb(lo) + i + 1) for i in range(hi - lo)]
    tot = [arb(0)] * nout; err = 0.0; nint = 0
    while stack:
        a, b = stack.pop(); m = (a + b) / 2; hl = (b - a) / 2; best = math.inf
        for B in BS:
            Bb = arb(B); rho = (Bb + (Bb * Bb + hl * hl).sqrt()) / hl
            if rho.lower() < 1.15: continue
            Ax = hl * (rho + 1 / rho) / 2; sup = 0.0
            for i in range(KX):
                re = arb((m - Ax + 2 * Ax * (i + arb("0.5")) / KX).mid(), float((Ax / KX).upper()) * 1.0001)
                for jj in range(KY):
                    im = arb((Bb * (jj + arb("0.5")) / KY).mid(), float((Bb / (2 * KY)).upper()) * 1.0001)
                    for v in gfun(acb(re, im), True): sup = max(sup, float(abs(v).upper()))
            e = float((hl * Erho(rho)).upper()) * sup
            if not math.isfinite(e): continue
            best = min(best, e)
            if best < tol / 50: break
        if best <= tol or float(hl.mid()) < 1e-4:
            for (t, w) in GL:
                vals = gfun(m + hl * t, False)
                tot = [x + w * hl * v for x, v in zip(tot, vals)]
            err += best; nint += 1
        else:
            stack += [(a, m), (m, b)]
    return [x + arb(0, err * 1.000001) for x in tot], err, nint
# ---------------------------------------------------------------- table construction for one level
def level_range(j):
    C = abs(d1) + abs(d2) * R + abs(d3)
    for i in range(2, j + 1): C = C + WPC + ST['sig'][i - 1] * R + abs(aa[i])   # +WPC: piece overlap at level i-1
    return C
def build_piece(args):
    j, chains, p, c0s = args
    c0 = arb(c0s); sg = ST['sig'][j]; ctr = c0 + (p + arb("0.5")) * WPC
    xs = [(arb.pi() * i / NDEG).cos() for i in range(NDEG + 1)]
    sups = [sup_level(ch, j + 1) for ch in chains]
    vals = []; maxerr = 0.0
    for x in xs:
        c = ctr + HLI * x
        g = lambda u, cplx: [f_level(ch, j + 1, c + sg * u, cplx) * phi(u) for ch in chains]
        I, er, _ = integrate(g, len(chains))
        vals.append([v.real if isinstance(v, acb) else v for v in [Ii + arb(0, sp * MASS1) for Ii, sp in zip(I, sups)]])
        maxerr = max(maxerr, er)
    # Interpolate the exact midpoints of the node enclosures and add Lebesgue * max node radius
    # (Chebyshev points: Lebesgue constant <= (2/pi) log(n+1) + 1, ATAP Thm 15.2); avoids the n-fold radius blow-up.
    LEB = float(((2 / arb.pi()) * arb(NDEG + 1).log() + 1).upper())
    out = []
    for q in range(len(chains)):
        mids, rad = [], LEB * max(float(vals[i][q].rad()) for i in range(NDEG + 1))
        for kk in range(NDEG + 1):
            s_ = arb(0)
            for i in range(NDEG + 1):
                term = arb(vals[i][q].mid()) * (arb.pi() * i * kk / NDEG).cos()
                s_ += term / 2 if i in (0, NDEG) else term
            ak = 2 * s_ / NDEG
            if kk in (0, NDEG): ak = ak / 2
            mids.append(ak.mid().str(30)); rad += float(ak.rad())
        out.append((mids, rad * 1.000001))
    return p, out, maxerr
def build_level(j, chains, log):
    t0 = time.time()
    C = level_range(j); NP = int(math.ceil(float((2 * C / WPC).upper()))); c0 = -(NP * WPC) / 2
    with Pool(NPROC) as pool:
        res = pool.map(build_piece, [(j, chains, p, c0.str(40, radius=True)) for p in range(NP)], chunksize=1)
    sg = ST['sig'][j]; sig_lo = arb(sg.lower())
    for q, ch in enumerate(chains):
        sp = sup_level(ch, j + 1)
        best = math.inf
        for i in range(1, 400):
            rho = arb(1) + arb(i) / 40; B = HLI * (rho - 1 / rho) / 2
            best = min(best, float((4 * sp * (B * B / (2 * sig_lo * sig_lo)).exp() * rho ** (-NDEG) / (rho - 1)).upper()))
        coefs = [None] * NP; radsum = [0.0] * NP
        for p, out, _ in res: coefs[p], radsum[p] = out[q]
        t = Table(dict(name=ch, level=j, C0s=c0.str(40, radius=True), coefs=coefs, radsum=radsum, delta=best * 1.000001,
                       sup=sp, sig_lo_s=arb(sig_lo).str(40, radius=True)))
        t.setup(); TABLES[(ch, j)] = t
    mr = max(max(t_.radsum) for (c_, jj), t_ in TABLES.items() if jj == j and c_ in chains)
    log(f"  level {j}: chains {chains}, c-range +-{float(C.upper()):.3f}, {NP} pieces, max quad err/node "
        f"{max(r[2] for r in res):.1e}, max coef-radius sum {mr:.1e}, interp err <= "
        f"{max(TABLES[(c_, j)].delta for c_ in chains):.1e}, {time.time()-t0:.0f}s")
# ---------------------------------------------------------------- z-level expectations
def zlevel(items):
    """items: list of (factor_kind, chain); returns enclosures of E_z avg_{e,h1} factor*T^chain_1(c1)."""
    def g(z, cplx):
        out = [zero(cplx)] * len(items)
        for e in (1, -1):
            o1 = om1(e, z)
            for h1 in (1, -1):
                c1 = d1 * e + d2 * z + d3 * h1 * o1; cache = {}
                for i, (fk, ch) in enumerate(items):
                    if ch not in cache: cache[ch] = Tval(ch, 1, c1, cplx) if ch != 'OM1SQ' else o1 * o1
                    T = cache[ch]
                    fac = {'e': e, 'z': z, 'h1om1': h1 * o1, '1': 1}[fk]
                    out[i] = out[i] + fac * T
        return [x * phi(z) / 4 for x in out]
    I, er, n = integrate(g, len(items))
    res = []
    for (fk, ch), x in zip(items, I):
        sp = 1.0 if ch == 'OM1SQ' else (TABLES[(ch, 1)].sup if (ch, 1) in TABLES else 1.0)
        tail = sp * (TAILZ if fk == 'z' else MASS1) * 1.0001
        res.append((x.real if isinstance(x, acb) else x) + arb(0, tail))
    return res, er
# ---------------------------------------------------------------- main
if __name__ == '__main__':
    T0 = time.time(); logf = open(os.path.join(HERE, 'certk_run.log'), 'w')
    def log(s): print(s, flush=True); logf.write(s + '\n'); logf.flush()
    log(f"k = {K}; params = {json.dumps(P)}")
    ST['sig'] = {}; ST['v'] = {}
    v1, _ = zlevel([('1', 'OM1SQ')]); v1 = v1[0]
    ST['v'][1] = v1; ST['sig'][1] = bb[1] * v1.sqrt(); log(f"v1 = {v1}")
    for r in range(2, K):
        ch = f'V{r}'
        for j in range(r - 2, 0, -1): build_level(j, [ch], log)
        (vr,), _ = zlevel([('1', ch)])
        ST['v'][r] = vr; log(f"v{r} = {vr}   ({time.time()-T0:.0f}s)")
        if r <= K - 2: ST['sig'][r] = bb[r] * vr.sqrt()
    ST['S'] = (tau ** 2 + bb[K - 1] ** 2 * ST['v'][K - 1]).sqrt()
    log(f"sig = {ST['sig']}  S = {ST['S']}")
    # main chains, levels k-2 .. 1
    for j in range(K - 2, 0, -1):
        chains = ['X', 'DX', 'W', f'O{K-1}'] + [f'{t}{r}' for r in range(j + 1, K - 1) for t in ('O', 'P')]
        build_level(j, chains, log)
    items = [('e', 'X'), ('z', 'X'), ('h1om1', 'X'), ('1', 'DX')]
    for r in range(2, K - 1): items += [('1', f'O{r}'), ('1', f'P{r}')]
    items += [('1', f'O{K-1}'), ('1', 'W')]
    vals, er = zlevel(items); D = dict(zip([f"{fk}*{ch}" for fk, ch in items], vals))
    EF = [(D['e*X'], D['z*X']), (D['h1om1*X'], bb[1] * D['1*DX'])]
    for r in range(2, K - 1): EF.append((D[f'1*O{r}'], bb[r] * D[f'1*P{r}']))
    EF.append((D[f'1*O{K-1}'], D['1*W']))
    names = ['E[eps F], E dF/dz'] + [f'E[eta{r} om{r} F], E dF/dw{r}' for r in range(1, K)]
    for nm, (x, y) in zip(names, EF): log(f"{nm:32s} = {x}   {y}")
    V = sum(x * y for x, y in EF)
    log(f"V{K} = {V}   width = {float(2 * V.rad()):.3e}")
    log(f"V{K} lower endpoint: {V.lower()}   upper endpoint: {V.upper()}")
    prev = P.get('prev_lower')
    if prev: log(f"V{K} > {prev} : {bool(V > arb(prev))}")
    log(f"runtime {time.time()-T0:.0f}s")
    json.dump({'V': V.str(30, radius=True), 'lower': V.lower().str(25), 'v': {r: x.str(30, radius=True) for r, x in ST['v'].items()}},
              open(os.path.join(HERE, 'result.json'), 'w'))
