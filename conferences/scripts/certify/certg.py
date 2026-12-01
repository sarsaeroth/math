# Rigorous Arb certificate of V_k for the RBF-weight family (continuum/V<k>g_point.md).
# Structure (see RECURSION_G.md):
#  * exact (dyadic) noise scales sig~_r chosen near b_r sqrt(v_r); everything is computed rigorously at sig~, and the
#    difference to the true sig* (defined by v*_r = E om_r(L_r)^2) is bounded by score-function Lipschitz bounds
#    |d/dsig_i E[H]| <= C_H / sig_i  (C = sqrt2 sup|H|, sqrt7 for H = U_i F), propagated through the triangular system;
#  * forward densities p_r of L_r (r = 2..k-1) as piecewise Chebyshev tables;
#  * backward tables TX_j(c) = E f_{j+1}(c + sig_j U), TU_j(c) = E[U f_{j+1}(c + sig_j U)], f_j(L) = avg_eta TX_j(L+a eta om(L));
#  * E[eta_r om_r F] = int p_r avg eta om TX_r(c_r), E[U_r F] = int p_r avg TU_r(c_r)  (Stein: E dF/dw_r = E[U_r F]/sqrt v_r).
import sys, os, json, math, time
import multiprocessing
from flint import arb, acb, ctx
PREC = int(os.environ.get('PREC', '200')); ctx.prec = PREC
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from readg import read
CFG = dict(TOL=float(os.environ.get('TOL', '1e-40')), R=float(os.environ.get('RU', '14.5')), NQ=int(os.environ.get('NQ', '24')),
           NDEG=int(os.environ.get('NDEG', '48')), YP=float(os.environ.get('YP', '24')), YT=float(os.environ.get('YT', '24')),
           YI=float(os.environ.get('YI', '16')), NPROC=int(os.environ.get('NPROC', '16')))
SQ2, SQ2PI = arb(2).sqrt(), (2 * arb.pi()).sqrt()
def phi(x): return (-x * x / 2).exp() / SQ2PI
def erf_(x): return x.erf()
R = arb(CFG['R']); RF = CFG['R']
MASS1 = float((1 - (R / SQ2).erf()).upper()) * 1.001          # P(|U| > R)
EUT = float((2 * phi(R)).upper()) * 1.001                     # E[|U|; |U| > R]
PHIR = float(phi(R).upper()) * 1.001                          # phi(R)
NQ = CFG['NQ']; GL = [arb.legendre_p_root(NQ, i, weight=True) for i in range(NQ)]
def Erho(rho): return 64 / (15 * (rho * rho - 1) * rho ** (2 * (NQ - 1)))
# ------------------------------------------------------------------ RBF weights (exact centres, exp(gamma) coefficients)
class RBFw:
    def __init__(s, gam, c0, dc, h):
        s.C = [arb(g).exp() for g in gam]; s.c0, s.dc, s.h = arb(c0), arb(dc), arb(h)
        s.n = len(gam); s.cen = [s.c0 + j * s.dc for j in range(s.n)]
        s.fc0, s.fdc, s.fh = float(s.c0.mid()), float(s.dc.mid()), float(s.h.mid())
        s.D = 16 * s.fh; s.Cmax = max(float(x.upper()) for x in s.C); s.full = s.n <= 4   # few terms: sum all, no tail
        s.i2h2 = 1 / (2 * s.h * s.h)
        D = arb(s.D); s.tailc = float((2 * s.Cmax * (-(D * D) * s.i2h2).exp() / (1 - (-D * s.dc / (s.h * s.h)).exp())).upper()) * 1.001
    def ev(s, x):
        """omega(x) for an arb or acb ball.  Terms with |Re x - c_j| >= D are bounded by the lattice tail
        sum_{m>=0} 2 Cmax e^{-(D+m dc)^2/(2h^2)} e^{y^2/(2h^2)}  (|e^{-(t+iy)^2/2h^2}| = e^{-t^2/2h^2} e^{y^2/2h^2})."""
        cplx = isinstance(x, acb)
        re = x.real if cplx else x
        m = float(re.mid()); rad = float(re.rad())
        lo = max(0, int(math.ceil((m - rad - s.D - s.fc0) / s.fdc)) - 1); hi = min(s.n - 1, int(math.floor((m + rad + s.D - s.fc0) / s.fdc)) + 1)
        if s.full: lo, hi = 0, s.n - 1
        acc = acb(0) if cplx else arb(0)
        for j in range(lo, hi + 1):
            t = x - s.cen[j]; acc += s.C[j] * (-(t * t) * s.i2h2).exp()
        y = float(x.imag.abs_upper()) if cplx else 0.0
        if s.full: return acc
        tb = s.tailc * (math.exp(y * y / (2 * s.fh * s.fh) * 1.000001 + 1e-12) if y > 0 else 1.0)
        return acc + (acb(arb(0, tb), arb(0, tb)) if cplx else arb(0, tb))
    def sup(s):
        """rigorous sup over R of omega (grid of real balls of width h/8, plus the far tail)."""
        a = s.fc0 - s.D - 1; b = s.fc0 + (s.n - 1) * s.fdc + s.D + 1; w = s.fh / 8; best = 0.0; x = a
        while x < b:
            best = max(best, float(s.ev(arb(x + w / 2, w / 2 * 1.0001)).upper())); x += w
        return max(best, s.tailc)
PARAMS = os.environ.get('PARAMS', os.path.join(HERE, 'params.txt'))
if PARAMS.endswith('.json'):        # bump-form point (step4_cert/k*/params.json): single-Gaussian weights
    J = json.load(open(PARAMS)); K = J['k']
    P = dict(k=K, d=[J['d1'], J['d2'], J['d3'], J['b']['1']], a=[J['a'][str(r)] for r in range(2, K)],
             b=[J['b'][str(r)] for r in range(2, K)], tau=J['tau'], prev=J.get('prev_lower'))
    OM1 = RBFw(["0"], J['mu1'], "1", J['s1']); OM = {r: RBFw(["0"], "0", "1", J['h'][str(r)]) for r in range(2, K)}
else:                               # RBF point (continuum/V<k>g_params.txt)
    P = read(PARAMS); K = P['k']
    OM1 = RBFw(P['g1'], P['u0'], P['du'], P['h1']); OM = {r: RBFw(P['g'][r - 2], P['c0'], P['dc'], P['h']) for r in range(2, K)}
d1, d2, d3, d4 = [arb(x) for x in P['d']]
aa = {r: arb(P['a'][r - 2]) for r in range(2, K)}; bb = {1: d4, **{r: arb(P['b'][r - 2]) for r in range(2, K)}}
tau = arb(P['tau'])
# ------------------------------------------------------------------ adaptive Gauss-Legendre with explicit ellipse bounds
BS = [0.005, 0.01, 0.02, 0.04, 0.08, 0.15, 0.3, 0.6]
KX, KY = 6, 2
def integrate(gfun, nout, lo, hi, tol, step):
    lo, hi = arb(lo), arb(hi); n0 = max(1, int(math.ceil(float(((hi - lo) / step).upper()))))
    stack = [(lo + (hi - lo) * i / n0, lo + (hi - lo) * (i + 1) / n0) for i in range(n0)]
    tot = [arb(0)] * nout; err = 0.0; nint = 0
    while stack:
        a, b = stack.pop(); m = (a + b) / 2; hl = (b - a) / 2; best = math.inf; fhl = float(hl.mid())
        for B in BS:
            if B < 0.3 * fhl: continue
            Bb = arb(B); rho = (Bb + (Bb * Bb + hl * hl).sqrt()) / hl
            Ax = hl * (rho + 1 / rho) / 2; sup = 0.0
            for i in range(KX):
                re = arb((m - Ax + 2 * Ax * (i + arb("0.5")) / KX).mid(), float((Ax / KX).upper()) * 1.0001)
                for jj in range(KY):
                    im = arb((Bb * (jj + arb("0.5")) / KY).mid(), float((Bb / (2 * KY)).upper()) * 1.0001)
                    for v in gfun(acb(re, im), True): sup = max(sup, float(abs(v).upper()))
            e = float((hl * Erho(rho)).upper()) * sup
            if not math.isfinite(e): break
            if e < best: best = e
            if best < tol / 30: break
        if best <= tol or fhl < 1e-6:
            for (t, w) in GL:
                vals = gfun(m + hl * t, False)
                tot = [x + w * hl * v for x, v in zip(tot, vals)]
            err += best; nint += 1
        else:
            stack += [(a, m), (m, b)]
    return [x + arb(0, err * 1.000001) for x in tot], err, nint
# ------------------------------------------------------------------ piecewise Chebyshev tables
WPC = arb("0.25"); HLI = WPC * 33 / 64; NDEG = CFG['NDEG']; TOL = CFG['TOL']
LEB = float(((2 / arb.pi()) * arb(NDEG + 1).log() + 1).upper())          # Lebesgue constant bound (ATAP Thm 15.2)
XS = [(arb.pi() * i / NDEG).cos() for i in range(NDEG + 1)]
COSM = [[(arb.pi() * i * kk / NDEG).cos() for i in range(NDEG + 1)] for kk in range(NDEG + 1)]
def clen(a, t):
    b1 = arb(0); b2 = arb(0)
    for kk in range(len(a) - 1, 0, -1): b1, b2 = a[kk] + 2 * t * b1 - b2, b1
    return a[0] + t * b1 - b2
class Tab:
    """True function T on R; table on [-NP W/2, NP W/2]; kind 'X': |T| <= sup, 'U': |T| <= sup (E|U| < 0.8 built in),
    'P': density 0 <= T <= sup.  Off-axis: X: sup e^{y^2/2s^2}; U: sup e^{y^2/2s^2}(0.8 + y/s)/0.8;
    P: e^{y^2/2s^2} sup_{Re} T (pointwise lemma for Gaussian mixtures)."""
    def __init__(s, d):
        s.__dict__.update(d); s.mids = [[arb(x) for x in co] for co in s.coefs]; s.NP = len(s.mids)
        s.c0 = -(s.NP * WPC) / 2; s.fc0 = float(s.c0.mid()); s.sig_lo = arb(s.siglo_s)
        s.mk = [float(sum(abs(a[kk]) * kk * kk for kk in range(len(a))).upper()) for a in s.mids]   # Markov: |T_k'| <= k^2
        s.crude = arb(s.sup / 2, s.sup / 2 * 1.0001) if s.kind == 'P' else arb(0, s.sup * 1.0001)
    def piece(s, c):
        p = int(math.floor((float(c.mid()) - s.fc0) / 0.25))
        if not (0 <= p < s.NP): return None, None
        t = (c - (s.c0 + (p + arb("0.5")) * WPC)) / HLI
        return (p, t) if t.abs_upper() <= 1 else (None, None)
    outfn = None        # rigorous enclosure of the true function outside the table range (set by build)
    def ev(s, c):
        p, t = s.piece(c)
        if p is None: return s.outfn(c) if s.outfn else s.crude
        return clen(s.mids[p], t) + arb(0, s.radsum[p] + s.delta)
    def realsup(s, x):
        p, t = s.piece(x)
        if p is None: return min(s.sup, float(abs(s.outfn(x)).upper())) if s.outfn else s.sup
        tm = arb(t.mid()); v = abs(clen(s.mids[p], tm)) + arb(t.rad()) * s.mk[p] + s.radsum[p] + s.delta
        return min(s.sup, float(v.upper()))
    def cb(s, z):
        y = float(z.imag.abs_upper()); f = float(((arb(y) ** 2) / (2 * s.sig_lo ** 2)).exp().upper())
        if s.kind == 'X': r = s.sup * f
        elif s.kind == 'U': r = s.sup * f * (0.8 + y / float(s.sig_lo.lower())) / 0.8
        else: r = f * s.realsup(z.real)
        return acb(arb(0, r), arb(0, r))
    def get(s, c, cplx): return s.cb(c) if cplx else s.ev(c)
def interp_delta(kind, sup, sig):
    sl = float(arb(sig.lower()).mid()); best = math.inf; hl = float(HLI.mid())
    for i in range(1, 800):
        rho = 1 + i / 40; B = hl * (rho - 1 / rho) / 2
        M = sup * math.exp(B * B / (2 * sl * sl)) * ((0.8 + B / sl) / 0.8 if kind == 'U' else 1)
        best = min(best, 4 * M * rho ** (-NDEG) / (rho - 1))
    return best * 1.01
TABS = {}; ST = {}
def node_values(job, x):
    """Rigorous enclosures (list) of the tabulated functions at the real ball x."""
    kind, lev = job
    if kind == 'dens2':                     # p_2(x) = E avg phi_{sig1}(x - c1)
        sg = ST['sig'][1]
        def g(z, cplx):
            acc = 0
            for e in (1, -1):
                o = OM1.ev(e * z)
                for h1 in (1, -1): acc = acc + phi((x - d1 * e - d2 * z - d3 * h1 * o) / sg)
            return [acc * phi(z) / (4 * sg)]
        I, er, _ = integrate(g, 1, -RF, RF, TOL, 0.25)
        return [I[0] + arb(0, float((1 / (sg * SQ2PI)).upper()) * MASS1)]
    if kind == 'dens':                      # p_{lev+1}(x) = int p_lev(L) avg phi_sig(x - L - a eta om(L)) dL
        r = lev; sg = ST['sig'][r]; a = aa[r]; om = OM[r]; pt = TABS[('P', r)]
        Wd = float((sg * R + abs(a) * ST['supom'][r]).upper())
        def g(L, cplx):
            o = om.ev(L); acc = 0
            for e in (1, -1): acc = acc + phi((x - L - e * a * o) / sg)
            return [pt.get(L, cplx) * acc / (2 * sg)]
        xm = float(x.mid())
        I, er, _ = integrate(g, 1, xm - Wd, xm + Wd, TOL, float(sg.mid()) / 2)
        return [I[0] + arb(0, PHIR / float(sg.lower()))]
    if kind == 'back':                      # TX_lev(x), TU_lev(x)
        j = lev; sg = ST['sig'][j]; nxt = j + 1; a = aa[nxt]; om = OM[nxt]
        def f(L, cplx):
            o = om.ev(L); acc = 0
            for e in (1, -1):
                c = L + e * a * o
                acc = acc + ((c / (ST['S'] * SQ2)).erf() if nxt == K - 1 else TABS[('X', nxt)].get(c, cplx))
            return acc / 2
        def g(u, cplx):
            v = f(x + sg * u, cplx) * phi(u); return [v, u * v]
        I, er, _ = integrate(g, 2, -RF, RF, TOL, 0.5)
        return [I[0] + arb(0, MASS1), I[1] + arb(0, EUT)]
def build_piece(args):
    job, p, NP = args
    ctr = -(NP * WPC) / 2 + (p + arb("0.5")) * WPC
    vals = [node_values(job, ctr + HLI * xx) for xx in XS]
    out = []
    for q in range(len(vals[0])):
        mids = [arb(vals[i][q].mid()) for i in range(NDEG + 1)]
        rad = LEB * max(float(vals[i][q].rad()) for i in range(NDEG + 1))
        co = []
        for kk in range(NDEG + 1):
            s_ = arb(0)
            for i in range(NDEG + 1):
                t = mids[i] * COSM[kk][i]; s_ += t / 2 if i in (0, NDEG) else t
            ak = 2 * s_ / NDEG
            if kk in (0, NDEG): ak = ak / 2
            co.append(ak); rad += float(ak.rad())
        out.append(([x.mid().str(PREC // 3 + 5) for x in co], rad * 1.000001))
    return p, out
CACHE = os.environ.get('CACHE', os.path.join(HERE, 'cache')); os.makedirs(CACHE, exist_ok=True)
def build(job, names, kinds, sups, sig, Y, log, outfns=None):
    fn = os.path.join(CACHE, f"{job[0]}_{job[1]}.json")
    t0 = time.time(); NP = 2 * int(math.ceil(Y / 0.25))
    if os.path.exists(fn):
        D = json.load(open(fn))
    else:
        with multiprocessing.get_context('fork').Pool(CFG['NPROC']) as pool:
            res = pool.map(build_piece, [(job, p, NP) for p in range(NP)], chunksize=1)
        res.sort(); D = {}
        for q, nm in enumerate(names):
            D[str(q)] = dict(coefs=[r[1][q][0] for r in res], radsum=[r[1][q][1] for r in res])
        json.dump(D, open(fn, 'w'))
    for q, (nm, kd, sp) in enumerate(zip(names, kinds, sups)):
        d = dict(D[str(q)]); d.update(kind=kd, sup=sp, siglo_s=arb(sig.lower()).str(50), delta=interp_delta(kd, sp, sig))
        TABS[nm] = Tab(d)
        if outfns: TABS[nm].outfn = outfns[q]
    log(f"  table {job}: {NP} pieces on +-{NP*0.125:.2f}, max radius {max(max(TABS[n].radsum) for n in names):.2e}, "
        f"interp err {max(TABS[n].delta for n in names):.1e}, {time.time()-t0:.0f}s")
def moments(r, which):
    """int over [-YI,YI] of p_r(L) * [1, om^2] (which='v') or [1, avg eta om F_r, avg U F_r] (which='f')."""
    pt = TABS[('P', r)]; om = OM[r]; a = aa[r]; S = ST.get('S')
    def g(L, cplx):
        p = pt.get(L, cplx); o = om.ev(L)
        if which == 'v': return [p, p * o * o]
        A = 0; B = 0
        for e in (1, -1):
            c = L + e * a * o
            if r == K - 1:
                A = A + e * o * (c / (S * SQ2)).erf(); B = B + ST['sig'][r] * 2 * phi(c / S) / S
            else:
                A = A + e * o * TABS[('X', r)].get(c, cplx); B = B + TABS[('U', r)].get(c, cplx)
        return [p, p * A / 2, p * B / 2]
    I, er, n = integrate(g, 3 if which == 'f' else 2, -CFG['YI'], CFG['YI'], TOL, 0.1)
    tailm = max(0.0, float((1 - I[0]).upper()))
    so = ST['supom'][r]
    if which == 'v': return I[0], I[1] + arb(0, tailm * so * so)
    supB = 0.8 if r < K - 1 else float((ST['sig'][r] * 2 / (SQ2PI * S)).upper())
    return I[0], I[1] + arb(0, tailm * so), I[2] + arb(0, tailm * supB)
def zlevel(which):
    so1 = ST['supom1']
    def g(z, cplx):
        out = [0] * (1 if which == 'v' else 4)
        for e in (1, -1):
            o = OM1.ev(e * z)
            if which == 'v': out[0] = out[0] + o * o * 2; continue
            for h1 in (1, -1):
                c = d1 * e + d2 * z + d3 * h1 * o; tx = TABS[('X', 1)].get(c, cplx); tu = TABS[('U', 1)].get(c, cplx)
                out = [out[0] + e * tx, out[1] + z * tx, out[2] + h1 * o * tx, out[3] + tu]
        return [x * phi(z) / 4 for x in out]
    I, er, n = integrate(g, 1 if which == 'v' else 4, -RF, RF, TOL, 0.25)
    if which == 'v': return I[0] + arb(0, MASS1 * so1 * so1)
    return [I[0] + arb(0, MASS1), I[1] + arb(0, EUT), I[2] + arb(0, MASS1 * so1), I[3] + arb(0, MASS1 * 0.8)]
def up(x): return float(arb(x).upper())
def Phic(t):      # upper bound of Phi(-t) = P(N > t) for real arb t (returns arb >= true value)
    return arb((1 - (t / SQ2).erf()) / 2).upper() if t > 0 else arb(1)
def absmin(c):    # lower bound of |c| over the ball (arb >= 0)
    lo = abs(c).lower(); return lo if lo > 0 else arb(0)
def dens_out(sg, sc, A):
    """Outside bound for p = E phi_sg(x - G - B), G ~ N(0, sc^2), |B| <= A:
    p(x) <= P(|G| >= |x| - A - dl)/(sg sqrt(2pi)) + phi(dl/sg)/sg, dl = 14 sg."""
    dl = 14 * sg; tailk = phi(arb(14)) / sg; top = 1 / (sg * SQ2PI)
    def f(x):
        u = absmin(x) - A - dl
        b = (2 * Phic(u / sc) * top + tailk).upper() if u > 0 else top.upper()
        b = min(b, top.upper()); return arb(b / 2, b / 2)
    return f
def back_out(Ap, sp):
    """Outside bounds for TX, TU at level j: with L_k = c + G' + B', G' ~ N(0, sp^2 - tau^2), |B'| <= Ap:
    E[1 -+ F] <= 2 Phi(-(|c| - Ap)/sp) =: eps;  TX in [1-eps, 1] (c > 0) / [-1, -1+eps];  |TU| <= sqrt(2 eps)."""
    def eps(c):
        u = absmin(c) - Ap
        return min(arb(1), 2 * Phic(u / sp)) if u > 0 else arb(1)
    def fx(c):
        e_ = eps(c).upper()
        if c.lower() > 0: return arb(1) - arb(e_ / 2, e_ / 2)
        if c.upper() < 0: return arb(-1) + arb(e_ / 2, e_ / 2)
        return arb(0, 1)
    def fu(c):
        return arb(0, min(arb("0.8"), (2 * eps(c)).sqrt()).upper())
    return fx, fu
if __name__ == '__main__':
    T0 = time.time(); logf = open(os.path.join(HERE, os.environ.get('LOG', 'certg_run.log')), 'w')
    def log(s): print(s, flush=True); logf.write(s + '\n'); logf.flush()
    log(f"certg: k = {K}, params {PARAMS}, config {CFG}, prec {PREC}")
    ST['supom1'] = OM1.sup() * 1.000001; ST['supom'] = {r: OM[r].sup() * 1.000001 for r in range(2, K)}
    log(f"sup om1 = {ST['supom1']:.9f}, max_r sup om_r = {max(ST['supom'].values()):.9f}")
    S2 = arb(2).sqrt()
    # --- variances and exact scales sig~ (triangular system), with Lipschitz error propagation
    v1 = zlevel('v'); ST['v'] = {1: v1}; ST['vstar'] = {1: v1}
    sstar = d4 * v1.sqrt(); ST['sig'] = {1: arb(sstar.mid())}; e = {1: up(abs(sstar - ST['sig'][1]))}
    log(f"v1 = {v1}   sig~1 = {ST['sig'][1].str(20)}  e1 = {e[1]:.2e}")
    Afw = {2: abs(d1) + abs(d3) * ST['supom1']}          # |B| bound in c_1 and L_2 (beyond the Gaussian part)
    build(('dens2', 1), [('P', 2)], ['P'], [up(1 / (ST['sig'][1] * SQ2PI))], ST['sig'][1], CFG['YP'], log,
          [dens_out(ST['sig'][1], d2, Afw[2])])
    for r in range(2, K):
        mass, vh = moments(r, 'v')
        slo = {i: up(ST['sig'][i]) - e[i] for i in e}; slo = {i: max(1e-300, float(arb(ST['sig'][i]).lower()) - e[i]) for i in e}
        so = ST['supom'][r]
        dcr = sum(up(S2) * so * so / slo[i] * e[i] for i in e)                    # crude: sqrt(E om^4) <= sup om^2
        vhi = up(vh) + dcr
        Dr = sum(up(S2) * so * math.sqrt(vhi) / slo[i] * e[i] for i in e) * 1.000001   # sqrt(E om^4) <= sup om sqrt(v)
        vs = vh + arb(0, Dr); ST['v'][r] = vh; ST['vstar'][r] = vs
        sst = bb[r] * vs.sqrt(); ST['sig'][r] = arb((bb[r] * vh.sqrt()).mid()); e[r] = up(abs(sst - ST['sig'][r]))
        log(f"r={r}: mass[-YI,YI] = {mass.str(25)}; v~{r} = {vh.str(25)}; Lipschitz shift <= {Dr:.2e}; "
            f"sig~{r} = {ST['sig'][r].str(15)}, |sig*-sig~| <= {e[r]:.2e}   ({time.time()-T0:.0f}s)")
        if r <= K - 2:
            Afw[r + 1] = Afw[r] + abs(aa[r]) * ST['supom'][r]          # c_r = d2 Z + sum_{i<r} sig_i U_i + B, |B| <= Afw[r+1]
            sc = (d2 ** 2 + sum(ST['sig'][i] ** 2 for i in range(1, r))).sqrt()
            build(('dens', r), [('P', r + 1)], ['P'], [up(1 / (ST['sig'][r] * SQ2PI))], ST['sig'][r], CFG['YP'], log,
                  [dens_out(ST['sig'][r], sc, Afw[r + 1])])
    ST['S'] = (tau ** 2 + ST['sig'][K - 1] ** 2).sqrt(); log(f"S~ = {ST['S'].str(30)}")
    # --- backward tables
    for j in range(K - 2, 0, -1):
        Ap = sum((abs(aa[i]) * ST['supom'][i] for i in range(j + 1, K)), arb(0))
        sp = (tau ** 2 + sum(ST['sig'][i] ** 2 for i in range(j, K))).sqrt()
        build(('back', j), [('X', j), ('U', j)], ['X', 'U'], [1.0, 0.8], ST['sig'][j], CFG['YT'], log, list(back_out(Ap, sp)))
    # --- expectations at sig~
    EZ = zlevel('f'); Ef = {}
    for r in range(2, K):
        m, A, B = moments(r, 'f'); Ef[r] = (A, B)
    # --- shift to sig*: |E_H(sig*) - E_H(sig~)| <= sum_j C_Hj e_j / sig_j^lo
    slo = {i: float(arb(ST['sig'][i]).lower()) - e[i] for i in e}; sumE = sum(e[i] / slo[i] for i in e)
    sh = lambda C, rr=None: arb(0, (up(S2) * C * sumE + ((up(arb(7).sqrt()) - up(S2)) * e[rr] / slo[rr] if rr else 0)) * 1.000001)
    EeF = EZ[0] + sh(1); EzF = EZ[1] + sh(1); Es1 = EZ[2] + sh(ST['supom1']); Eu1 = EZ[3] + sh(1, 1)
    terms = [(EeF, EzF), (Es1, Eu1 / ST['vstar'][1].sqrt())]
    for r in range(2, K):
        A, B = Ef[r]; terms.append((A + sh(ST['supom'][r]), (B + sh(1, r)) / ST['vstar'][r].sqrt()))
    log(f"sum_j e_j/sig_j = {sumE:.2e}")
    log(f"E[eps F] = {terms[0][0]}   E[Z F] = {terms[0][1]}")
    for r, (A, B) in enumerate(terms[1:], 1): log(f"r={r}: E[eta om F] = {A}   E dF/dw = {B}")
    V = sum(x * y for x, y in terms)
    log(f"V{K} = {V}   width = {float(2 * V.rad()):.3e}")
    log(f"V{K} lower endpoint: {V.lower()}   upper endpoint: {V.upper()}")
    for nm, thr in [('prev', os.environ.get('PREV')), ('V8 lower', '0.3929021680349'), ('AMP', '0.391694')]:
        if thr: log(f"V{K} > {thr} ({nm}) : {bool(V > arb(thr))}")
    log(f"runtime {time.time()-T0:.0f}s")
