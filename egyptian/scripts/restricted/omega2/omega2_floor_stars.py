# Gap-free floor of the star base G(y) for V0 = primes <= y, computed without a full bitset.
#
# G(y) = subset sums of the items (all at scale Q = P_V0, i.e. integers):
#     pairs  Q/(uv)  (u < v in V0),
#     stars  Q e1(U)/r = (Q/P_U)(N_U/r)  for one (lightest) U per centre r, r prime, r >= RMIN, r | N_U.
# (Distinct centres => all unit fractions distinct; see omega2_small_stars.py.)
#
# Exact method (no approximation):
#  (1) truncated bitset of G on [0, M]  (exact: items > M cannot occur in sums <= M);  z* := 1 + (largest
#      x <= M not in G).
#  (2) extension lemma: sort items a_1 <= ... <= a_n, S_k = subset sums of a_1..a_k, sigma_k = a_1+..+a_k.
#      If S_k contains [z', sigma_k - z'] and a_{j+1} <= sigma_j - 2z' + 1 for all j >= k, then
#      S_n contains [z', sigma_n - z']   (S_{j+1} > [z', sigma_j - z'] u [z'+a, sigma_j - z' + a]).
#      With z' <= M+1 and (1) this gives G > [z*, sigma - z*], and z*-1 is not in G: the floor is exactly z*.
# Output: z*, gamma = z*/Q, and the number of stars.  Centres are factored in parallel (sympy).
# usage: python3 omega2_floor_stars.py y RMIN M [nproc] [starfile]   (RMIN = 0 means: next prime after y)
#   starfile: if given, the chosen stars are written there, one per line: "r w u1 u2 ..." (w = weight at scale Q)
import sys, time
from math import prod
from itertools import combinations
from multiprocessing import Pool
from fractions import Fraction
from sympy import primerange, factorint, nextprime

y = int(sys.argv[1]); RMIN = int(sys.argv[2]); M = int(sys.argv[3]); NP = int(sys.argv[4]) if len(sys.argv) > 4 else 4
V0 = list(primerange(2, y + 1)); Q = prod(V0)
if RMIN == 0: RMIN = nextprime(y)

def fac(U):
    PU = prod(U); NU = sum(PU // u for u in U)
    return U, PU, NU, list(factorint(NU))

if __name__ == "__main__":
    t0 = time.time()
    subs = [U for k in range(2, len(V0) + 1) for U in combinations(V0, k)]
    best = {}
    with Pool(NP) as pool:
        for U, PU, NU, fs in pool.imap_unordered(fac, subs, chunksize=16):
            for r in fs:
                if r in V0 or r < RMIN: continue
                w = (Q // PU) * (NU // r)                 # integer weight at scale Q
                assert w * r * PU == Q * NU
                if r not in best or w < best[r][0]: best[r] = (w, U)
    stars = sorted(best.items(), key=lambda kv: kv[1][0])
    items = sorted([Q // (a * b) for a, b in combinations(V0, 2)] + [w for _, (w, _) in stars])
    sig = sum(items)
    t1 = time.time()
    # (1) truncated bitset
    mask = (1 << (M + 1)) - 1; B = 1
    for x in items:
        if x > M: break
        B |= (B << x) & mask
    miss = (~B) & mask
    g = miss.bit_length() - 1             # largest x <= M not in G (or -1)
    zstar = g + 1
    if M - zstar < M // 4:
        print(f"y={y}: truncation M={M} too small (largest gap {g})"); sys.exit(1)
    # (2) extension: find k with S_k gap-free on [z', sigma_k - z'], z' = zstar
    zp = zstar; ok = False
    target = 4 * M
    while not ok:
        acc = 0; k = 0
        while k < len(items) and acc < target: acc += items[k]; k += 1
        if acc > 4 * 10**9: break
        S = 1
        for x in items[:k]: S |= S << x
        lo, hi = zp, acc - zp
        if hi >= lo and ((S >> lo) & ((1 << (hi - lo + 1)) - 1)) == (1 << (hi - lo + 1)) - 1:
            sj = acc; ok = True
            for j in range(k, len(items)):
                if items[j] > sj - 2 * zp + 1: ok = False; break
                sj += items[j]
            if not ok: print(f"  extension fails at item {j} (a={items[j]}, sigma_j={sj})")
        if not ok: target *= 4
        if not ok and k == len(items): break
    print(f"y={y} |V0|={len(V0)} Q={Q} RMIN={RMIN}: {len(stars)} stars, sigma_G/Q={sig/Q:.6f}, "
          f"smallest items {items[:6]}")
    if ok:
        print(f"  floor z* = {zstar}  (G > [z*, sigma-z*], z*-1 not in G; extension from k={k}, sigma_k={acc})  "
              f"gamma = z*/Q = {Fraction(zstar, Q)} = {zstar/Q:.4e}   [{time.time()-t0:.0f}s, factoring {t1-t0:.0f}s]")
    else:
        print(f"  truncated floor candidate z* = {zstar}, but extension NOT certified  [{time.time()-t0:.0f}s]")
    sys.stdout.flush()
    if len(sys.argv) > 5:
        with open(sys.argv[5], "w") as f:
            for r, (w, U) in sorted(stars):
                f.write(f"{r} {w} " + " ".join(map(str, U)) + "\n")
