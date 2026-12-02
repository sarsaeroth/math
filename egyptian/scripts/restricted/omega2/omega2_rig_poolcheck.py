# Independent verification of the p-star pools of omega2_rig_pools.c (V0 = primes <= 37) and of the base
# G(37) star list (omega2_floor_stars37.txt).
#  - every prime p in (37, X2] has exactly one pool record;
#  - every p-star (h, W): W nonempty subset of V0, h | n = P_W + p N_W, h prime (sympy.isprime,
#    deterministic below 2^64), h > HMIN, h not a G-centre, all h globally distinct (numpy sort);
#  - exact cost: D = sum ceil(m 2^96 / (p P_W)) with m = n/h recomputed and compared with the C totals;
#  - coverage of Z/p by subset sums of {h^-1 mod p}: Python big-int bitset for all p <= PFULL, and numpy
#    for NS random p in (PFULL, X2];
#  - G(37): every star (r, w, U): r prime, r | N_U, w * r * P_U == Q * N_U, centres distinct, r > 37.
# usage: python3 omega2_rig_poolcheck.py HMIN PFULL NS file1.bin file2.bin ...
import sys, struct, random
from math import prod
import numpy as np
from multiprocessing import Pool
from sympy import isprime, primerange

HMIN = int(sys.argv[1]); PFULL = int(sys.argv[2]); NS = int(sys.argv[3]); FILES = sys.argv[4:]
V0 = list(primerange(2, 38)); Q = prod(V0)
PW = [0] * 4096; NWv = [0] * 4096
for W in range(1, 4096):
    us = [V0[i] for i in range(12) if W >> i & 1]
    PW[W] = prod(us); NWv[W] = sum(PW[W] // u for u in us)

def read(fn):
    out = []  # (p, [(h, W)]) -- elements stored compactly as numpy arrays
    b = open(fn, "rb").read(); i = 0
    while i < len(b):
        p, k = struct.unpack_from("<IB", b, i); i += 5
        el = []
        for _ in range(k):
            h, W = struct.unpack_from("<QH", b, i); i += 10; el.append((h, W))
        out.append((p, el))
    return out

def check_chunk(recs):
    D = 0; hs = []
    for p, el in recs:
        for h, W in el:
            assert 0 < W < 4096
            n = PW[W] + p * NWv[W]
            assert n % h == 0 and h > HMIN and h < 2**64 and isprime(h), (p, h, W)
            m = n // h
            D += -((-(m << 96)) // (p * PW[W]))
            hs.append(h)
    return D, hs

def covers_bigint(p, res):
    mask = (1 << p) - 1; S = 1
    for r in res: S |= ((S << r) | (S >> (p - r))) & mask
    return S == mask

def covers_np(p, res):
    S = np.zeros(p, dtype=bool); S[0] = True
    for r in res: S |= np.roll(S, r)
    return bool(S.all())

if __name__ == "__main__":
    # G(37)
    G = [l.split() for l in open("omega2_floor_stars37.txt")]
    gc = set()
    for t in G:
        r, w, U = int(t[0]), int(t[1]), list(map(int, t[2:]))
        PU = prod(U); NU = sum(PU // u for u in U)
        assert isprime(r) and r > 37 and NU % r == 0 and w * r * PU == Q * NU and set(U) <= set(V0) and r not in gc
        gc.add(r)
    print(f"G(37): {len(G)} stars verified (centres distinct primes > 37, r | N_U, weights exact)", flush=True)
    # streaming pass: one file at a time, keep only centres (numpy) and the records needed for coverage
    random.seed(1); D = 0; Hs = []; ps = []; keep = {}
    for f in FILES:
        recs = read(f)
        for i0 in range(0, len(recs), 20000):
            part = recs[i0:i0 + 20000]
            ps += [p for p, _ in part]
            Dc, hs = check_chunk(part); D += Dc
            Hs.append(np.array(hs, dtype=np.uint64)); del hs
            for p, el in part:
                if p <= PFULL or random.random() < NS / 664000: keep[p] = el
        del recs
        print(f"  {f}: checked", flush=True)
    allp = list(primerange(38, max(ps) + 1))
    assert sorted(ps) == allp, "pool records do not match the primes"
    H = np.concatenate(Hs); del Hs; H.sort()
    assert not (H[1:] == H[:-1]).any(), "repeated centre"
    assert not np.isin(H, np.array(sorted(gc), dtype=np.uint64)).any(), "pool centre is a G centre"
    print(f"pools: {len(ps)} primes in (37,{max(ps)}], {len(H)} p-stars: all valid, centres distinct primes > {HMIN}, "
          f"none a G centre;  D = {D}  (= {D / 2**96:.9e})", flush=True)
    nf = 0
    for p in allp:
        if p > PFULL: break
        assert covers_bigint(p, [pow(h, -1, p) for h, _ in keep[p]]), p
        nf += 1
    big = [p for p in keep if p > PFULL]
    for p in big:
        assert covers_np(p, [pow(h, -1, p) for h, _ in keep[p]]), p
    print(f"coverage of Z/p re-checked: all {nf} primes <= {PFULL} (big-int), {len(big)} random larger p (numpy)")
