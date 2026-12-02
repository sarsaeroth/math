# sph_opt.py -- dense construction of 1 = sum 1/(pqr) (distinct sphenic) with few terms, cost-aware fixes.
# Start from all sphenic abr <= D (r = largest prime > B).  Eliminate primes r from the largest down: the
# congruence sum_{kept pairs} (ab)^-1 == X_r (mod r) is fixed by a min-cost set of modifications, where
# adding a pair with abr > D or dropping one with abr <= D costs |1 - LAM/(abr)| (LAM ~ D = marginal terms per
# unit weight).  Combos of <= 3 modifications are searched.  Finish with exact min-cardinality subset sum over
# the triples of primes <= B.  Usage: python3 sph_opt.py D [B=19] [LAM=D] [K=40]
import sys
from fractions import Fraction
from itertools import combinations
from math import prod
import numpy as np
from sympy import primerange

D = int(sys.argv[1]); B = int(sys.argv[2]) if len(sys.argv) > 2 else 19
LAM = float(sys.argv[3]) if len(sys.argv) > 3 else float(D)
K = float(sys.argv[4]) if len(sys.argv) > 4 else 40.0
MAXADD = 3000
ps = list(primerange(2, D // 6 + 2)); small = [p for p in ps if p <= B]
allp = list(primerange(2, 200000))

def best_fix(r, need, cand_set, lower):
    """exact min-cost 0/1 subset of modifications (drop a cand pair / add a non-cand pair with abr <= K*D)
    with residue sum == need (mod r): numpy knapsack over Z/r. Returns (cost, adds, drops)."""
    items = []
    for pr in cand_set:
        x = pr[0] * pr[1] * r
        items.append((LAM / x - 1, (-pow(pr[0] * pr[1], -1, r)) % r, 'd', pr))
    lim = K * D / r
    adds = []
    for i, a in enumerate(lower):
        if i + 1 >= len(lower) or a * lower[i + 1] > lim: break
        for b in lower[i + 1:]:
            if a * b > lim: break
            if (a, b) in cand_set: continue
            adds.append((1 - LAM / (a * b * r), pow(a * b, -1, r), 'a', (a, b)))
    adds.sort(); items += adds[:MAXADD]
    if need == 0 and all(it[0] >= 0 for it in items): return (0.0, [], [])
    dp = np.full(r, np.inf); dp[0] = 0.0; took = []
    for c, res, kind, pr in items:
        sh = np.roll(dp, res) + c
        t = sh < dp
        dp = np.where(t, sh, dp); took.append(t)
    if not np.isfinite(dp[need]): return None
    s = need; adds_, drops_ = [], []
    for idx in range(len(items) - 1, -1, -1):
        if took[idx][s]:
            c, res, kind, pr = items[idx]
            (adds_ if kind == 'a' else drops_).append(pr); s = (s - res) % r
    assert s == 0
    return (float(dp[need]), adds_, drops_)

R = Fraction(1); used = []; totcost = 0.0; nadd = ndrop = 0
for r in reversed([p for p in ps if p > B]):
    lower = [p for p in ps if p < r]
    cand = [(a, b) for a, b in combinations(lower, 2) if a * b * r <= D]
    if not cand: continue
    num, den = R.numerator, R.denominator
    X = (num * pow(den // r, -1, r)) % r if den % r == 0 else 0
    tot = sum(pow(a * b, -1, r) for a, b in cand) % r
    need = (X - tot) % r
    fx = best_fix(r, need, set(cand), lower)
    if fx is None: print("no fix at", r); sys.exit(1)
    c, adds, drops = fx; totcost += c; nadd += len(adds); ndrop += len(drops)
    if "-v" in sys.argv: print("r", r, "ncand", len(cand), "cost %.3f" % c, adds, drops)
    keep = [pr for pr in cand if pr not in drops] + adds
    sub = sum((Fraction(1, a * b) for a, b in keep), Fraction(0)) / r
    if sub > R: print("overshoot at", r); sys.exit(1)
    R -= sub; used += [a * b * r for a, b in keep]
    assert R.denominator % r != 0
P = prod(small); T = R * P; assert T.denominator == 1; T = int(T)
items = [P // prod(c) for c in combinations(small, 3)]
print("D", D, "LAM", LAM, "large terms", len(used), "adds", nadd, "drops", ndrop, "cost %.1f" % totcost,
      "residual %.5f" % float(R), "max small %.5f" % (sum(items) / P), flush=True)
if T < 0 or T > sum(items): print("residual out of range"); sys.exit(1)
INF = 255
cnt = np.full(T + 1, INF, dtype=np.uint8); cnt[0] = 0; masks = []
for x in items:
    imp = np.zeros(T + 1, dtype=bool)
    if x <= T:
        c = cnt[:T + 1 - x].astype(np.int16) + 1; c[cnt[:T + 1 - x] == INF] = INF; c = c.astype(np.uint8)
        better = c < cnt[x:]; cnt[x:][better] = c[better]; imp[x:] = better
    masks.append(np.packbits(imp))
if cnt[T] == INF: print("final residual not representable"); sys.exit(1)
t = T; smalls = []
for idx in range(len(items) - 1, -1, -1):
    if np.unpackbits(masks[idx][t // 8:t // 8 + 1])[t % 8]:
        x = items[idx]; smalls.append(P // x); t -= x
assert t == 0
dens = used + smalls
assert len(set(dens)) == len(dens)
s = sum(Fraction(1, d) for d in dens)
print("TOTAL terms:", len(dens), "small", len(smalls), " max den:", max(dens), " sum==1:", s == 1, flush=True)
if s == 1 and len(sys.argv) > 5:
    open(f"one_as_sphenic_dense_{len(dens)}.txt", "w").write("\n".join(map(str, sorted(dens))) + "\n")
