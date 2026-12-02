# char_quot.py -- obstruction Q ("central quotient"): if G = <a,b> is a nonabelian p-group with |Z| = z, then
# H = G/Z is a 2-generated capable group of order n/z, and for x in G with h = xZ != 1:
#   |C_G(x)| = z*|C_H(h)|/t with t | z (t = |x^G cap xZ|), |C_G(x)| >= z*o(h) (<x>Z <= C_G(x)), |C_G(x)| < n,
#   and |C_G(x)| is constant on H-classes.  So the noncentral part of F must be obtainable by assigning such a
#   value to every nontrivial H-class, each class of H contributing z*|class| elements.
# Q holds iff some candidate H admits such an assignment.  Data: char_hcl.txt (GAP, char_hcl.g).
# Usage: python3 char_quot.py   (tests soundness on 2-generated fractions and kills on the rest)
import re, sys
from functools import lru_cache
from collections import Counter, defaultdict
sys.path.insert(0, '.')
from char_obstr import load, L_ok

HCL = defaultdict(list)          # (p,k) -> list of (id, capable, [(C, o, cnt)])
for line in open('char_hcl.txt'):
    m = re.match(r'(\d+) (\d+) (\d+) (\w+) (.*)', line)
    p, k, i, cap, rest = m.groups()
    trip = [tuple(map(int, t)) for t in re.findall(r'\[ \[ (\d+), (\d+) \], (\d+) \]', rest)]
    HCL[(int(p), int(k))].append((int(i), cap == 'true', trip))

def vp(x, p):
    v = 0
    while x % p == 0: x //= p; v += 1
    return v

def Q_ok(p, n, ce, need_cap=True):
    z = ce.count(n)
    if z == n: return True
    target = Counter(c for c in ce if c != n)          # centralizer order -> #classes
    tgt = {c: k * (n // c) for c, k in target.items()}  # -> #elements
    keys = sorted(tgt)
    kH = vp(n // z, p)
    for hid, cap, trip in HCL.get((p, kH), []):
        if need_cap and not cap: continue
        groups = []
        for C, o, cnt in trip:
            size = (n // z) // C
            allowed = []
            t = 1
            while t <= z:
                c = z * C // t
                if c >= z * o and c < n and c in tgt: allowed.append(keys.index(c))
                t *= p
            groups.append((z * size, cnt, tuple(allowed)))
        @lru_cache(maxsize=None)
        def go(gi, rem):
            if gi == len(groups): return all(r == 0 for r in rem)
            w, cnt, allowed = groups[gi]
            def dist(j, left, rem):
                if j == len(allowed) - 1 or left == 0:
                    if left and not allowed: return False
                    if left:
                        a = allowed[j]; r = list(rem); r[a] -= w * left
                        if r[a] < 0: return False
                        return go(gi + 1, tuple(r))
                    return go(gi + 1, rem)
                a = allowed[j]
                for u in range(left, -1, -1):
                    if w * u > rem[a]: continue
                    r = list(rem); r[a] -= w * u
                    if dist(j + 1, left - u, tuple(r)): return True
                return False
            if not allowed: return False
            return dist(0, cnt, rem)
        if go(0, tuple(tgt[c] for c in keys)): return True
    return False

if __name__ == "__main__":
    rows = load()
    byk = defaultdict(lambda: defaultdict(lambda: [False, []]))
    for p, N, rk, gid, ce in rows:
        e = byk[(p, N)][ce]
        if rk <= 2: e[0] = True
        e[1].append((rk, gid))
    for (p, N) in sorted(byk):
        n = p ** N; D = byk[(p, N)]
        two = [ce for ce, v in D.items() if v[0]]; non = [ce for ce, v in D.items() if not v[0]]
        sQ = all(Q_ok(p, n, ce) for ce in two)
        kQ = [ce for ce in non if not Q_ok(p, n, ce)]
        kL = [ce for ce in non if not L_ok(p, n, ce)]
        both = [ce for ce in non if Q_ok(p, n, ce) and L_ok(p, n, ce)]
        print(f"{p}^{N}: only d>=3 {len(non)}; Q sound {sQ}; Q kills {len(kQ)}; L(+L4) kills {len(kL)}; "
              f"L+Q kills {len(non) - len(both)}")
        for ce in both:
            print("    survivor |Z|=%d sizes %s" % (ce.count(n), sorted(Counter(n // c for c in ce).items())))
