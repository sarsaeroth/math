# Test necessary compatibility conditions on (CE, DEG) pairs, orders <= 128.
import re, sys
from math import gcd
from functools import lru_cache
from collections import Counter, defaultdict

data = defaultdict(list)
for line in open('sm_data/pair_1_128.txt'):
    m = re.match(r'(\d+) (\d+) \[(.*?)\] \[(.*?)\]', line)
    n, i = int(m[1]), int(m[2])
    H = tuple(sorted(int(x) for x in m[3].split(',')))
    D = tuple(sorted(int(x) for x in m[4].split(',')))
    data[n].append((i, H, D))
DEGS = {n: {D for _, _, D in v} for n, v in data.items()}
REAL = {n: {(H, D) for _, H, D in v} for n, v in data.items()}

def divisors(m): return [d for d in range(1, m+1) if m % d == 0]

def partitions_ok(items, nparts, target, key, ones_per, nwith, want_first=None):
    """Can multiset `items` (sorted tuple) be split into nparts parts, each summing
    (under key) to target, such that exactly nwith parts contain ones_per copies of
    the unit item (value 1) and the others none?  If want_first is given, return the
    set of possible 'first parts' (a part with ones) for which the rest works."""
    c1 = items.count(1)
    if c1 != ones_per * nwith: return set() if want_first else False
    rest = tuple(x for x in items if x != 1)
    vals = sorted(set(rest), reverse=True)

    @lru_cache(maxsize=None)
    def fill(cnt, a, b):  # cnt: counts of vals; a parts-with-ones left, b parts-without left
        if a == 0 and b == 0: return all(c == 0 for c in cnt)
        # fill one part: prefer a part with ones if a>0 (order irrelevant since parts are identical in type)
        if a > 0:
            t = target - ones_per * key(1)
            return any(fill(c2, a-1, b) for c2 in subsums(cnt, t))
        return any(fill(c2, a, b-1) for c2 in subsums(cnt, target))

    def subsums(cnt, t, j=0, cur=None):
        # yield remaining counts after removing a sub-multiset of key-sum t (canonical: by value index)
        if cur is None: cur = list(cnt)
        if t == 0:
            yield tuple(cur); return
        if j >= len(vals) or t < 0: return
        v = key(vals[j])
        for take in range(min(cur[j], t // v), -1, -1):
            cur[j] -= take
            yield from subsums(cnt, t - take*v, j+1, cur)
            cur[j] += take
        return

    cnt0 = tuple(rest.count(v) for v in vals)
    if not want_first:
        return fill(cnt0, nwith, nparts - nwith)
    res = set()
    t = target - ones_per * key(1)
    for c2 in set(subsums(cnt0, t)):
        if fill(c2, nwith-1, nparts-nwith):
            part = tuple(sorted([1]*ones_per + [v for v, a, b in zip(vals, cnt0, c2) for _ in range(a-b)]))
            res.add(part)
    return res

def orbit_counts(mult, sizes):
    """possible numbers of orbits o with mult = sum of o elements of `sizes`"""
    reach = {0: {0}}
    poss = [set() for _ in range(mult+1)]; poss[0] = {0}
    for s in range(1, mult+1):
        for a in sizes:
            if a <= s:
                poss[s] |= {o+1 for o in poss[s-a]}
    return poss[mult]

def sumset(sets):
    acc = {0}
    for S in sets: acc = {a+b for a in acc for b in S}
    return acc

def check(n, H, D, upto):
    """return name of first failed condition, or None"""
    k = len(H)
    if len(D) != k: return 'K'
    z, l = H.count(1), D.count(1)
    if any((n//z) % d or d*d > n//z for d in D): return 'ITO'
    if max(H) > n // l: return 'COSET'
    if PGROUP and pg_fail(n, H, D, z, l): return 'PGRP'
    if upto == 'COSET': return None
    ws = [w for w in divisors(z) if (n//l) % w == 0 and l % (z//w) == 0]
    mH, mD = Counter(H), Counter(D)
    okw = []
    for w in ws:
        # orbit-divisibility (R6)
        if any(mH[h] % (z // gcd(gcd(z, h), w)) for h in mH if h > 1): continue
        if any(mD[d] % (l // gcd(l*w//z, d*d)) for d in mD if d > 1): continue
        okw.append(w)
    if not okw: return 'ORBDIV'
    if upto == 'ORBDIV': return None
    okw2 = []
    for w in okw:
        if not partitions_ok(H, l, n//l, lambda x: x, w, z//w): continue
        if not partitions_ok(D, z, n//z, lambda x: x*x, l*w//z, z//w): continue
        okw2.append(w)
    if not okw2: return 'PART'
    if upto == 'PART': return None
    for w in okw2:
        # Lin-orbit counts on Irr, Z-orbit counts on classes
        linc = sumset([{1}] + [orbit_counts(mD[d], sorted({l//s for s in divisors(gcd(l*w//z, d*d))})) for d in mD if d > 1])
        zc = sumset([{1}] + [orbit_counts(mH[h], sorted({z//s for s in divisors(gcd(w, h))})) for h in mH if h > 1])
        idparts = partitions_ok(H, l, n//l, lambda x: x, w, z//w, want_first=True)
        if not any(len(p) in linc for p in idparts): continue
        trparts = partitions_ok(D, z, n//z, lambda x: x*x, l*w//z, z//w, want_first=True)
        if not any(len(p) in zc and p in DEGS[n//z] for p in trparts): continue
        if upto == 'ORBCOUNT': return None
        # G/Z: class sizes h/s, one per Z-orbit; must form a realized (CE,DEG) pair of order n/z
        qce = zquot_ces(mH, z, w)
        if any((q, p) in REAL[n//z] for q in qce for p in trparts): return None
    return 'ZQUOT'

PGROUP = '--pg' in sys.argv
def pprime(n):
    for p in range(2, n+1):
        if n % p == 0:
            m = n
            while m % p == 0: m //= p
            return p if m == 1 else None
def subset_sum(vals, t):
    S = {0}
    for v in vals: S |= {s+v for s in S if s+v <= t}
    return t in S
def pg_fail(n, H, D, z, l):
    p = pprime(n)
    if p is None or z == n: return False
    # Vaughan-Lee: |G'| <= p^(b(b+1)/2), p^b = max class size
    b = round(__import__('math').log(max(H), p))
    if n // l > p ** (b*(b+1)//2): return True
    # Isaacs-Passman: cd in {1,p} => abelian subgroup of index p, or |G:Z| = p^3
    if max(D) == p:
        a = subset_sum([h for h in H if h <= p], n // p)
        bb = (n // z == p**3) and max(H) <= p*p
        if not (a or bb): return True
    # Taussky: |G:G'| = p^2 => maximal class => |Z| = p and some |C(x)| = p^2
    if l == p*p and (z != p or max(H) != n // (p*p)): return True
    return False

def zquot_ces(mH, z, w):
    opts = []
    for h in mH:
        if h == 1: continue
        ss = divisors(gcd(w, h))
        # multisets of s with sum z/s = mH[h]
        res = set()
        def rec(rem, i, cur):
            if rem == 0: res.add(tuple(sorted(h//s for s in cur))); return
            for j in range(i, len(ss)):
                if z//ss[j] <= rem: rec(rem - z//ss[j], j, cur+[ss[j]])
        rec(mH[h], 0, [])
        opts.append(res)
    acc = {(1,)}
    for S in opts: acc = {tuple(sorted(a+b)) for a in acc for b in S}
    return acc


tot = Counter(); fakes_left = []
for n in sorted(data):
    CEs = sorted({H for _, H, _ in data[n]}); DGs = sorted(DEGS[n])
    real = {(H, D) for _, H, D in data[n]}
    for H in CEs:
        for D in DGs:
            r = check(n, H, D, None)
            tot['cand'] += 1
            if (H, D) in real:
                tot['real'] += 1
                if r is not None: print('BUG: realized pair fails', r, n, H, D)
            else:
                tot['killed_by_' + str(r)] += 1
                if r is None: fakes_left.append((n, H, D))
print(tot)
print('surviving non-realized pairs:', len(fakes_left))
byn = Counter(n for n, _, _ in fakes_left); print(sorted(byn.items()))
for f in fakes_left[:40]:
    n, H, D = f
    print(n, dict(sorted(Counter(H).items())), dict(sorted(Counter(D).items())))
