# Generator of Lean-checkable completeness data for the enumeration of ridge-connected families.
# Usage: gen.py CASE   (CASE as in CASES below); writes CASE.pkl
# For each level f = 1..FMAX: the list of classes (canonical families on 0..m-1, facets sorted tuples,
# family sorted), and for each class Y at level f-1 (in list order) the witnesses for every extension
# in the exact enumeration order of the Lean checker (Cert/Check.lean):
#   for F in Y, for x in F, G = F - x, for w in range(m_Y + 1), w not in G, H = G + w, H not in Y,
#   E2(Y + H) >= thr2(f): witness (index of the class at level f, swap list sigma) with
#   sort(sigma(Y + H)) == class.
import sys, pickle, time
import os
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.environ.get("CERT_DATA", HERE)
from math import comb

CASES = {
    # name: (k, t, kind, targets {f: e_min (unordered pairs)})
    'B34': (3, 4, 'B', {6: 10, 7: 15, 8: 21}),
    'B46': (4, 6, 'B', {8: 17, 9: 26, 10: 36}),
    'B47': (4, 7, 'B', {10: 29, 11: 39, 12: 50}),
    'B57': (5, 7, 'B', {9: 27}),
    'B58': (5, 8, 'B', {10: 26, 11: 39, 12: 55}),
    'B68': (6, 8, 'B', {10: 38}),
    'B69': (6, 9, 'B', {11: 37, 12: 57}),
    'B710': (7, 10, 'B', {12: 51}),
    'L3': (3, 2, 'L', {1: 0, 2: 0, 3: 0, 4: 0, 5: 0}),
    'L4': (4, 2, 'L', {1: 0, 2: 0, 3: 0, 4: 0, 5: 0, 6: 0, 7: 0}),
}

def thresholds(targets):
    fmax = max(targets)
    thr = {fmax: targets[fmax]}
    for f in range(fmax - 1, 0, -1):
        r = thr[f + 1] - f
        if f in targets:
            r = min(r, targets[f])
        thr[f] = max(0, r)
    return thr

def refine(fam, col, n):
    inc = [[] for _ in range(n)]
    for T in fam:
        for v in T:
            inc[v].append(T)
    while True:
        sig = []
        for v in range(n):
            s = sorted(tuple(sorted(col[u] for u in T if u != v)) for T in inc[v])
            sig.append((col[v], tuple(s)))
        order = sorted(set(sig))
        rk = {s: i for i, s in enumerate(order)}
        new = [rk[s] for s in sig]
        if len(order) == len(set(col)):
            return new
        col = new

def canon(fam):
    """fam: tuple of sorted tuples. Returns (canonical family, dict vertex -> label)."""
    verts = sorted({v for T in fam for v in T})
    comp = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    cf = [tuple(comp[v] for v in T) for T in fam]
    S = set(cf)
    best = [None, None]

    def swap_is_aut(u, v):
        for T in cf:
            if (u in T) != (v in T):
                if tuple(sorted(v if x == u else (u if x == v else x) for x in T)) not in S:
                    return False
        return True

    def rec(col):
        col = refine(cf, col, n)
        cells = {}
        for v, c in enumerate(col):
            cells.setdefault(c, []).append(v)
        if len(cells) == n:
            lab = tuple(sorted(tuple(sorted(col[v] for v in T)) for T in cf))
            if best[0] is None or lab < best[0]:
                best[0] = lab
                best[1] = list(col)
            return
        c0 = min(c for c in cells if len(cells[c]) > 1)
        reps = []
        for v in cells[c0]:
            if not any(swap_is_aut(u, v) for u in reps):
                reps.append(v)
        for v in reps:
            new = [2 * c for c in col]
            new[v] = 2 * col[v] - 1
            rec(new)

    rec([0] * n)
    return best[0], {v: best[1][comp[v]] for v in verts}

def swaps_for(lab, N):
    """swap list l with applySwaps l v = lab[v] for v in lab (a partial injective map into range(N))."""
    p = dict(lab)
    used = set(p.values())
    free_t = [x for x in range(N) if x not in used]
    for v in range(N):
        if v not in p:
            p[v] = free_t.pop()
    out = []
    p = [p[v] for v in range(N)]
    while True:
        i = next((i for i in range(N) if p[i] != i), None)
        if i is None:
            break
        a, b = i, p[i]
        out.append((a, b))
        # p := swap(a,b) o p
        p = [b if x == a else (a if x == b else x) for x in p]
    return out

def apply_swaps(l, v):
    for a, b in reversed(l):
        v = b if v == a else (a if v == b else v)
    return v

def diff1(H, F):
    return len(set(H) - set(F)) == 1

def e2(fam):
    return sum(1 for A in fam for B in fam if diff1(A, B))

def extensions(Y):
    m = 1 + max(max(T) for T in Y)
    S = set(Y)
    for F in Y:
        for x in F:
            G = tuple(v for v in F if v != x)
            for w in range(m + 1):
                if w in G:
                    continue
                H = tuple(sorted(G + (w,)))
                if H in S:
                    continue
                yield H

def run(name):
    k, t, kind, targets = CASES[name]
    thr = thresholds(targets)
    fmax = max(targets)
    levels = [None, [tuple([tuple(range(k))])]]
    wits = [None, None]
    t0 = time.time()
    for f in range(2, fmax + 1):
        idx = {}
        cls = []
        W = []
        next_ = 0
        for Y in levels[f - 1]:
            e2Y = e2(Y)
            ws = []
            for H in extensions(Y):
                adj = sum(1 for F in Y if diff1(H, F))
                if e2Y + 2 * adj < 2 * thr[f]:
                    continue
                X = Y + (H,)
                c, lab = canon(X)
                if c not in idx:
                    idx[c] = len(cls)
                    cls.append(c)
                N = max(max(lab) + 1, max(lab.values()) + 1)
                sw = swaps_for(lab, N)
                ws.append((idx[c], sw))
            W.append(ws)
        levels.append(cls)
        wits.append(W)
        print(f'{name} f={f} thr={thr[f]} classes={len(cls)} witnesses={sum(len(w) for w in W)} '
              f'[{time.time()-t0:.0f}s]', flush=True)
    pickle.dump(dict(name=name, k=k, t=t, kind=kind, targets=targets, thr=thr, levels=levels, wits=wits),
                open(f'{DATA}/{name}.pkl', 'wb'))

if __name__ == '__main__':
    for nm in sys.argv[1:]:
        run(nm)
