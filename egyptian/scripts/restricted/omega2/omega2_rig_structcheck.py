# Independent check of sample certificates printed by omega2_rig_struct (lines "CERT p s0 k e:s ...").
# For each: s0 and every s prime (sympy), s < p, s >= p/2, s*e == s0 (mod p), e distinct; the integer
# subset sums of the e's contain p consecutive integers (Python big-int bitset); and, for p <= PMAX,
# the residues s^-1 mod p cover Z/p by subset sums (numpy, direct).
# usage: python3 omega2_rig_structcheck.py certfile PMAX
import sys
import numpy as np
from sympy import isprime
PMAX = int(sys.argv[2]); n = 0
for l in open(sys.argv[1]):
    if not l.startswith("CERT"): continue
    t = l.split(); p, s0, k = int(t[1]), int(t[2]), int(t[3])
    es = [tuple(map(int, x.split(":"))) for x in t[4:]]
    assert len(es) == k and isprime(p) and isprime(s0) and len({e for e, _ in es}) == k
    for e, s in es:
        assert isprime(s) and p // 2 < s < p and (s * e - s0) % p == 0
    ev = sorted(e for e, _ in es); i = 0
    seed = [e for e in ev if e <= 2**20]; chain = [e for e in ev if e > 2**20]
    B = 1
    for e in seed: B |= B << e
    bits = bin(B)[2:][::-1]; run = best = 0; bestend = -1
    for x, c in enumerate(bits):
        run = run + 1 if c == "1" else 0
        if run > best: best, bestend = run, x
    lo, hi = bestend - best + 1, bestend          # [lo, hi] subset sums of the seed
    for e in chain:                              # extension lemma
        assert e <= hi - lo + 1; hi += e
    assert hi - lo + 1 >= p, (p, lo, hi)
    if p <= PMAX:
        S = np.zeros(p, dtype=bool); S[0] = True
        for _, s in es: S |= np.roll(S, pow(s, -1, p))
        assert S.all()
    n += 1
print(f"{n} structured certificates verified independently (numpy coverage for p <= {PMAX})")
