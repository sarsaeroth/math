#!/usr/bin/env python3
"""Aggregate search A and B results; print statistics for REPORT.md.
usage: stats.py   (reads resultsA/*.txt, resultsB/*.txt; ignores *.tmp)"""
import glob, math, re

# ---------------- Search B ----------------
hits = {}            # p -> (n, q)
seg = {}             # segment start -> (end, nprimes, nhits, steps)
done_B = []
for fn in glob.glob('resultsB/B_*.txt') + glob.glob('resultsB/B_*.txt.tmp'):
    for line in open(fn):
        if line.startswith('# SEG'):
            _, _, a, b, k, nh, st = line.split()
            seg[int(a)] = (int(b), int(k), int(nh), float(st))
        elif line.startswith('# DONE'):
            done_B.append(line.strip())
        elif line.strip():
            f = line.split(); hits[int(f[0])] = (int(f[1]), int(f[2]))
hits[2] = (1, 1)  # s_1 = 2 = 1*2 (mod 4); p = 2 not run through searchB
# contiguous coverage
x = 0; cover = 0
while x in seg: cover = seg[x][0]; x = cover
print(f"Search B contiguous coverage: all primes p < {cover:,}")
print(f"  segments: {len(seg)}; total orbit steps: {sum(v[3] for v in seg.values()):.4g}")
H = sorted(p for p in hits if p < cover)
sq = [p for p in H if hits[p][1] == 0]
print(f"  primes p < {cover:.3g} dividing some s_n: {len(H)} ; square divisors found: {sq}")
viol = [p for p in H if p > 2 and 2 * hits[p][0] - 1 > p]
print(f"  violations of p >= 2n-1 (1-indexed): {viol}")
bad3 = [p for p in H if p > 3 and p % 3 != 1]
print(f"  divisors p>3 with p != 1 mod 3: {bad3}")

def lli(x): return math.log(math.log(math.log(x)))
print("\n  x        pi(x)        #S(x)   #S/pi    #S*log(x)/sqrt(x)   sum_{p in S,p<=x} 1/p")
pis = 1; cum_pi = {}   # pi(x) at segment ends (+1 for p=2)
for a in sorted(seg):
    if a >= cover: break
    pis += seg[a][1]; cum_pi[seg[a][0]] = pis
checkpoints = [10**k for k in range(7, 12) if 10**k <= cover]
checkpoints += [c for c in (2 * 10**9, 5 * 10**9, 2 * 10**10, 5 * 10**10) if c <= cover]
checkpoints = sorted(set(checkpoints + [cover]))
for c in checkpoints:
    S = [p for p in H if p < c]
    s1p = sum(1.0 / p for p in S)
    print(f"  {c:<10.3g} {cum_pi[c]:>12} {len(S):>8} {len(S)/cum_pi[c]:.2e} "
          f"{len(S)*math.log(c)/math.sqrt(c):>14.3f} {s1p:>20.6f}")
# small x checkpoints from hit list alone
# local-exponent fit: #S in dyadic-ish blocks vs sum 1/sqrt(p) over p = 1 mod 3
# heuristic constant c in Pr(p in S) ~ c / sqrt(p) for p = 1 mod 3, estimated per decade
print("\n  decade-wise: #S in [x/10, x), and c = #S / sum_{p=1 mod 3 in range} p^-1/2 (approx via pi blocks)")
for c in checkpoints:
    if c < 10**8 or c % 10 or c / 10 not in cum_pi and c // 10 not in cum_pi: continue
    lo = c // 10
    S = [p for p in H if lo <= p < c]
    # approximate sum over primes = 1 mod 3 of p^-1/2 using per-segment counts
    w = 0.0
    for a in sorted(seg):
        if a < lo or a >= c: continue
        b, k = seg[a][0], seg[a][1]
        w += 0.5 * k / math.sqrt((a + b) / 2)
    print(f"  [{lo:.0e},{c:.0e}): #S={len(S)}  c_hat={len(S)/w:.3f}")

# uniformity of q/p (Fermat-quotient-like residue) via KS statistic
U = sorted(hits[p][1] / p for p in H if p > 1000)
if U:
    m = len(U); D = max(max((i + 1) / m - u, u - i / m) for i, u in enumerate(U))
    print(f"\n  KS test q/p uniform on (0,1): m={m}, D={D:.4f}, sqrt(m)*D={math.sqrt(m)*D:.3f} (5% crit 1.36)")
mins = sorted(H[3:], key=lambda p: hits[p][1] / p)[:5]
print("  smallest q/p:", [(p, hits[p][0], hits[p][1], f"{hits[p][1]/p:.2e}") for p in mins])
# n vs sqrt(p)
R = [hits[p][0] / math.sqrt(p) for p in H if p > 1000]
if R:
    R.sort(); print(f"  n/sqrt(p) for hits (p>1000): median {R[len(R)//2]:.3f}, max {R[-1]:.3f}  (A180871: in practice n < 5 sqrt(p))")
exp_sq = sum(1.0 / p for p in H if p > 2)
print(f"\n  Heuristic expected # of p^2 hits among p<{cover:.3g} (sum 1/p over S, p>2): {exp_sq:.4f}")
print(f"  ... excluding p<=43 (s_1..s_4 known squarefree by inspection): "
      f"{sum(1.0/p for p in H if p > 43):.5f}")

# ---------------- Search A ----------------
print("\nSearch A:")
Ahits = {}; Adone = []
for fn in glob.glob('resultsA/A_*.txt'):
    for line in open(fn):
        if line.startswith('# DONE'):
            m = re.search(r'\[(\d+), (\d+)\) N=(\d+) primes=(\d+) hits=(\d+) time=([\d.]+)', line)
            Adone.append(tuple(int(m.group(i)) for i in range(1, 6)) + (float(m.group(6)),))
        elif line.strip() and not line.startswith('#'):
            f = line.split(); Ahits[int(f[0])] = (int(f[1]), int(f[2]))
Adone.sort(); x = 3; ccov = 3
for d in Adone:
    if d[0] == x: x = d[1]; ccov = x
print(f"  contiguous coverage: all primes 3 <= p < {ccov:,}  (N = {Adone[0][2] if Adone else '?'})")
print(f"  primes tested: {sum(d[3] for d in Adone if d[1] <= ccov):,}; "
      f"wall time: {sum(d[5] for d in Adone):.0f}s")
AH = sorted(p for p in Ahits if p < ccov)
print(f"  primes p dividing some s_n (n<=N): {len(AH)}; square divisors: "
      f"{[p for p in AH if Ahits[p][1] == 0]}")
print("  largest 15 found:", [(p, Ahits[p][0]) for p in AH[-15:]])
# heuristic count of such primes in [a,b): (N-1)*ln(ln b/ln a)  (s_n=f(s_{n-1}), f has 2 roots mod p=1(3))
for a, b in [(10**9, 10**10), (10**10, 10**11), (10**11, 10**12), (10**12, 10**13)]:
    if b > ccov: break
    k = len([p for p in AH if a <= p < b])
    print(f"  [{a:.0e},{b:.0e}): found {k}, heuristic {99*math.log(math.log(b)/math.log(a)):.1f}")
big = [p for p in AH if p >= 10**9]
print(f"  expected # p^2 hits among these p >= 1e9: sum 1/p = {sum(1.0/p for p in big):.3e}")
# consistency check A vs B on overlap
ov = [p for p in AH if p < cover]
inc = [p for p in ov if p not in hits or hits[p][0] != Ahits[p][0] or hits[p][1] != Ahits[p][1]]
miss = [p for p in H if p > 2 and hits[p][0] <= 100 and p < ccov and p not in Ahits]
print(f"  A/B overlap (p<{min(cover,ccov):.3g}): {len(ov)} A-hits, inconsistencies {inc}, B-hits(n<=100) missing in A {miss}")
