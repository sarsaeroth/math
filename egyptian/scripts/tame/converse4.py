# converse4.py -- large-scale test of "F determines delta -> G(delta)" over ALL admissible G-functions.
# An admissible G-function for (e,d) is delta -> gcd(r^delta - 1, e) (delta | d) for some unit r mod e of order d.
# By CRT it is a product of q-local functions g_q(delta) = gcd(r^delta-1, q^a), and these are explicit:
#   odd q, ord_{q^a} r = m q^k (m | q-1, 0<=k<=a-1):  g_q = 1 if m !| delta, else q^(a-k+min(v_q delta, k))
#   q=2, a=1: g=2.   a>=2, r = 1 mod 4, ord 2^k (0<=k<=a-2): g = 2^(a-k+min(v_2 delta,k))
#                    a>=2, r = 3 mod 4, ord 2^k (1<=k<=max(1,a-2)): g = 2 (delta odd), 2^(a-k+min(v_2 delta,k)) (delta even)
# F = multiset of denominators: for delta | d, o | delta: phi(d/delta)*W(o)/o copies of d*G(delta)/o,
#   W(o) = sum_{delta | o} mu(o/delta) G(delta).
# Usage: python3 converse4.py N [selftest]
import sys
from math import gcd
from collections import defaultdict
from itertools import product
from sympy import factorint, divisors, totient, mobius

def vq(x, q):
    v = 0
    while x % q == 0:
        x //= q; v += 1
    return v

def local_types(q, a):
    """list of (order, function delta -> exponent of q in gcd(r^delta-1, q^a)) for all orders/types"""
    out = []
    if q != 2:
        for m in divisors(q - 1):
            for k in range(a):
                out.append((m * q**k, ('odd', q, a, m, k)))
    else:
        if a == 1:
            out.append((1, ('2one',)))
        else:
            for k in range(0, a - 1):
                out.append((2**k, ('2plus', a, k)))
            for k in range(1, max(2, a - 1)):
                out.append((2**k, ('2minus', a, k)))
    return out

def local_val(t, delta):
    """q-part of gcd(r^delta-1, q^a) for type t"""
    if t[0] == 'odd':
        _, q, a, m, k = t
        if delta % m: return 1
        return q ** (a - k + min(vq(delta, q), k))
    if t[0] == '2one': return 2
    if t[0] == '2plus':
        _, a, k = t
        return 2 ** (a - k + min(vq(delta, 2), k))
    _, a, k = t
    if delta % 2: return 2
    return 2 ** (a - k + min(vq(delta, 2), k))

def lcm(a, b): return a * b // gcd(a, b)

def Gfuncs(e, N):
    """yield (d, Gtuple over divisors(d)) for all admissible G with e*d <= N"""
    fac = factorint(e)
    locs = [local_types(q, a) for q, a in fac.items()]
    seen = set()
    for combo in product(*locs):
        d = 1
        for o, _ in combo: d = lcm(d, o)
        if e * d > N: continue
        Ds = divisors(d)
        G = []
        for delta in Ds:
            g = 1
            for _, t in combo: g *= local_val(t, delta)
            G.append(g)
        G = tuple(G)
        if (d, G) in seen: continue
        seen.add((d, G))
        yield d, G

_cache = {}
def divdata(d):
    if d not in _cache:
        Ds = divisors(d)
        idx = {x: i for i, x in enumerate(Ds)}
        sub = [[(idx[o], int(mobius(x // o))) for o in Ds if x % o == 0 and mobius(x // o) != 0] for x in Ds]
        divs = [[idx[o] for o in Ds if x % o == 0] for x in Ds]
        phis = [int(totient(d // x)) for x in Ds]
        _cache[d] = (Ds, sub, divs, phis)
    return _cache[d]

def fraction(e, d, G):
    Ds, sub, divs, phis = divdata(d)
    W = [sum(mu * G[j] for j, mu in sub[i]) for i in range(len(Ds))]
    F = defaultdict(int)
    for i, delta in enumerate(Ds):
        for j in divs[i]:
            o = Ds[j]
            if W[j]:
                F[d * G[i] // o] += phis[i] * W[j] // o
    return tuple(sorted(F.items()))

def selftest(N=3000):
    # compare against brute force over all units r
    sys.stdout, _o = __import__('io').StringIO(), sys.stdout
    from tame_structure import tame_r
    sys.stdout = _o
    from collections import Counter
    bad = 0; tot = 0
    for e in range(2, 400):
        got = set()
        for d, G in Gfuncs(e, N): got.add((d, G))
        ref = set()
        for r in range(1, e):
            if gcd(r, e) != 1: continue
            dd = 1; x = r % e
            while x != 1 % e: x = x * r % e; dd += 1
            if e * dd > N: continue
            G = tuple(gcd(r**x - 1, e) for x in divisors(dd))
            ref.add((dd, G))
            if tot < 3000:
                F1 = tuple(sorted(Counter(tame_r(r, e, dd)).items())); F2 = fraction(e, dd, G)
                tot += 1
                if F1 != F2: bad += 1
        if got != ref: print("G-set mismatch e=", e); bad += 1
    print("selftest: mismatches", bad, "(fraction checks:", tot, ")")

if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 10**5
    if len(sys.argv) > 2 and sys.argv[2] == 'selftest':
        selftest(); sys.exit()
    e0 = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    e1 = int(sys.argv[3]) if len(sys.argv) > 3 else N
    byF = {}            # hash(F) -> (e, d, hash(G))   (cross-e test; hash collisions only give false alarms, rechecked)
    ncases = nshare = nshare2 = 0; amb_fixed = []; amb_cross = []
    for e in range(e0, e1 + 1):
        loc = {}        # fixed e: F -> (d, G)
        fe = factorint(e)
        for d, G in Gfuncs(e, N):
            F = fraction(e, d, G)
            ncases += 1
            if any(d % q == 0 for q in fe): nshare += 1
            if e % 2 == 0 and d % 2 == 0: nshare2 += 1
            if F in loc and loc[F] != (d, G): amb_fixed.append((e, loc[F], (d, G)))
            loc[F] = (d, G)
            hF = hash(F); val = (e, d, hash(G))
            if hF in byF and byF[hF] != val: amb_cross.append((byF[hF], val))
            byF[hF] = val
    print("N=", N, "e in [%d,%d]" % (e0, e1), "admissible (e,d,G):", ncases, " with gcd(e,d)>1:", nshare, " with 2|gcd(e,d):", nshare2)
    print("fixed e: F -> >1 (d,G):", len(amb_fixed), amb_fixed[:5])
    print("across e (f=d), by hash (recheck if nonzero):", len(amb_cross), amb_cross[:5])
