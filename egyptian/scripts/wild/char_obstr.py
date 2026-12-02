# char_obstr.py -- characterization test for class equations of 2-generated p-groups.
# Data: char_profiles.txt ("p N rank id [centralizer orders]", GAP) and profiles_rank.txt (2-groups, older run).
# Obstruction L ("lines", strengthens F of README): for nonabelian G = <a,b>, the classes split into
#   Phi (n/p^2 elements, containing Z) and the p^2-1 nontrivial cosets of Phi, each n/p^2 elements,
#   grouped into p+1 lines (maximal subgroups minus Phi) of p-1 cosets each, such that
#   (L1) the p-1 cosets of one line carry the SAME multiset of class sizes (x -> x^k is a class-preserving
#        bijection xPhi -> x^k Phi);
#   (L2) every class outside Phi has size s with p <= s <= n/(p|Z|)   (C(x) <= M_j, |C(x):C_Phi(x)| = p);
#   (L3) min size on line j times min size on line k >= n/|Z| for j != k (C(x) cap C(y) = Z).
# Usage: python3 char_obstr.py
import sys
from collections import Counter, defaultdict
from itertools import combinations_with_replacement

def load():
    rows = []
    for fn, fmt in (("char_profiles.txt", 5), ("profiles_rank.txt", 4)):
        try:
            for line in open(fn):
                a, ce = line.split("[")
                f = a.split()
                ce = tuple(int(x) for x in ce.strip().rstrip("]").split(",") if x.strip())
                p, N, rk = int(f[0]), int(f[1]), int(f[2])
                gid = int(f[3]) if fmt == 5 else None
                rows.append((p, N, rk, gid, ce))
        except FileNotFoundError:
            pass
    return rows

def coset_types(sizes_avail, total, lo, hi):
    S = sorted(s for s in sizes_avail if lo <= s <= hi)
    out = []
    def rec(i, rem, cur):
        if rem == 0: out.append(tuple(cur)); return
        if i == len(S): return
        s = S[i]
        for k in range(rem // s, -1, -1):
            rec(i + 1, rem - k * s, cur + [s] * k)
    rec(0, total, [])
    return out

def L4_ok(p, n, z, cnt, lines):
    r"""lines: list of (type Counter, min). Phi = remaining classes. Class-count identity:
    each coset of line j has |Z|/p + phi_j classes, phi_j = # Phi\Z classes attached to M_j (C(g)Phi = M_j).
    Size-p classes of Phi\Z must be attached; an attached class with centralizer c needs >= c/p elements
    y in the coset with |C(y)| > p|Z|."""
    if z % p: return False
    rem = cnt.copy()
    for t, m in lines:
        for s, c in t.items(): rem[s] -= (p - 1) * c
    rem[1] -= z
    phis = []; caps = []
    for t, m in lines:
        k = sum(t.values()); ph = k - z // p
        if ph < 0: return False
        phis.append(ph)
        caps.append(sum(c * s for s, c in t.items() if n // s > p * z))   # elements with |C(y)| > p|Z|
    tot = sum(phis)
    phi_cls = sorted((s for s, c in rem.items() if s > 1 for _ in range(c)))   # Phi\Z class sizes, ascending
    if len(phi_cls) < tot: return False
    mand = [s for s in phi_cls if s == p]
    if len(mand) > tot: return False
    # choose: all mandatory + (tot - #mand) classes with the largest sizes (smallest requirement c/p)
    others = [s for s in phi_cls if s != p]
    chosen = mand + (others[len(others) - (tot - len(mand)):] if tot > len(mand) else [])
    req = sorted(((n // s) // p for s in chosen), reverse=True)
    lines_sorted = sorted(zip(caps, phis), reverse=True)
    capleft = [ph for _, ph in lines_sorted]
    for r in req:
        ok = False
        for i, (cp, ph) in enumerate(lines_sorted):
            if cp < r: break
            if capleft[i] > 0:
                last = i
        # assign to the last eligible line with capacity (most constrained-first ordering of req)
        cand = [i for i, (cp, ph) in enumerate(lines_sorted) if cp >= r and capleft[i] > 0]
        if not cand: return False
        capleft[cand[-1]] -= 1
    return True

USE_L4 = True
def L_ok(p, n, ce, need_L1=True):
    z = ce.count(n)
    if z == n: return True
    cnt = Counter(n // c for c in ce)
    Q = n // z; T = n // (p * p)
    types = [Counter(t) for t in coset_types(cnt, T, p, n // (p * z))]
    types = [(t, min(t)) for t in types if all((p - 1) * t[s] <= cnt[s] for s in t)]
    mult = p - 1 if need_L1 else 1
    # choose p+1 lines (types with repetition); with L1 each line uses (p-1) copies of one type.
    # Without L1 (old F-like test) we would need per-coset freedom; only the L1 version is used here.
    def rec(start, k, used, mins, chosen=()):
        if k == 0: return (not USE_L4) or L4_ok(p, n, z, cnt, list(chosen))
        for i in range(start, len(types)):
            t, m = types[i]
            if any(m * mm < Q for mm in mins): continue
            if mins and m * m < Q and k > 1 and i == start: pass
            nu = used.copy(); ok = True
            for s, c in t.items():
                nu[s] += mult * c
                if nu[s] > cnt[s]: ok = False; break
            if not ok: continue
            # a type repeated on two lines needs m*m >= Q
            nm = mins + [m]
            ch = chosen + ((t, m),)
            if rec(i, k - 1, nu, nm, ch) if m * m >= Q else rec(i + 1, k - 1, nu, nm, ch):
                return True
        return False
    return rec(0, p + 1, Counter(), [])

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
        sound = all(L_ok(p, n, ce) for ce in two)
        left = [ce for ce in non if L_ok(p, n, ce)]
        print(f"{p}^{N}: fractions {len(D)}, 2-gen {len(two)}, only d>=3 {len(non)}; L sound on 2-gen: {sound}; "
              f"L kills {len(non) - len(left)}/{len(non)}")
        for ce in left:
            z = ce.count(n)
            print("    survivor |Z|=%d sizes %s groups(rank,id) %s" % (z, sorted(Counter(n // c for c in ce).items()),
                                                                     D[ce][1][:6]))
