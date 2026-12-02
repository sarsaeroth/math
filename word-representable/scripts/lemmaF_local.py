"""Exhaustive check of the local lemmas behind Lemma F (finite; no search heuristics).
Models (old vertices get arbitrary colours subject to the stated constraints; new vertices are chosen):
 T   : diamond expansion at xy. old x,y,w,w2 (triangles xyw, xyw2 before), edges xw,xw2,yw,yw2; new a,b,z with
       xa,xb,ab,az,bz,zy; c(z)=c(x). Faces x a z y w, x b z y w2; triangles xab, abz.
       Constraint on old colours: proper, and the old 4-cycle x w y w2 is not bad (it is a 4-cycle of the old graph).
 H   : quasi-edge H0 at diamond edge qr of a TW graph; old q,r,w1,w2 with qw1,qw2,rw1,rw2 (w1,w2 non-adjacent);
 HK4 : same on K4 (w1 ~ w2).
For each base colouring and each placement on a new 5-face (edge placement (d): F1,F2; chord placement (e) whose
ends have a unique common neighbour in the model and at least one new end: E1,E2), some choice of new colours
gives: proper, every new face <= 3 colours, every new 4-cycle not bad, and the placement conditions."""
import itertools

def bad(cols):  # cols of a 4-cycle in cyclic order
    if len(set(cols)) < 4: return False
    return any(all((cols[i] - cols[0]) % 4 == (d * i) % 4 for i in range(4)) for d in (1, 3))

def cycles4(E):
    adj = {}
    for u, v in E: adj.setdefault(u, set()).add(v); adj.setdefault(v, set()).add(u)
    out = set()
    for a in adj:
        for b, d in itertools.combinations(adj[a], 2):
            for c in adj[b] & adj[d]:
                if c != a:
                    cyc = (a, b, c, d); r = [cyc[i:] + cyc[:i] for i in range(4)]; r += [tuple(reversed(t)) for t in r]
                    out.add(min(r))
    return out, adj

def model(kind):
    if kind == 'T':
        old = ['x', 'y', 'w', 'w2']; new = ['a', 'b', 'z']
        E_old = [('x', 'w'), ('x', 'w2'), ('y', 'w'), ('y', 'w2')]
        E_new = [('x', 'a'), ('x', 'b'), ('a', 'b'), ('a', 'z'), ('b', 'z'), ('z', 'y')]
        faces = [['x', 'a', 'z', 'y', 'w'], ['x', 'b', 'z', 'y', 'w2']]
        fixed = {'z': 'x'}
        oldcheck = [('x', 'w', 'y', 'w2')]
    else:
        old = ['q', 'r', 'w1', 'w2']; new = list('abcdef')
        E_old = [('q', 'w1'), ('q', 'w2'), ('r', 'w1'), ('r', 'w2')] + ([('w1', 'w2')] if kind == 'HK4' else [])
        E_new = [tuple(e) for e in ['ab', 'ac', 'bc', 'ad', 'de', 'df', 'ef']] + [('q', 'e'), ('q', 'b'), ('r', 'f'), ('r', 'c')]
        faces = [['a', 'b', 'q', 'e', 'd'], ['a', 'c', 'r', 'f', 'd'], ['q', 'b', 'c', 'r', 'w1'], ['q', 'e', 'f', 'r', 'w2']]
        fixed = {}
        oldcheck = [('q', 'w1', 'r', 'w2')]
    return old, new, E_old, E_new, faces, fixed, oldcheck

OPP = lambda s, t: (s - t) % 4 == 2

def run(kind):
    old, new, E_old, E_new, faces, fixed, oldcheck = model(kind)
    E = E_old + E_new
    C4, adj = cycles4(E)
    newset = set(new)
    newC4 = [cy for cy in C4 if set(cy) & newset]
    placements = []
    for fi, f in enumerate(faces):
        for i in range(5):
            placements.append(('d', fi, i))
            c1, c2, c3 = f[i], f[(i + 1) % 5], f[(i + 2) % 5]
            com = adj[c1] & adj[c3]
            if com == {c2} and ({c1, c3} & newset):
                placements.append(('e', fi, i))
    nbase = failures = 0
    free = [v for v in new if v not in fixed]
    for oc in itertools.product(range(4), repeat=len(old)):
        col0 = dict(zip(old, oc))
        if any(col0[u] == col0[v] for u, v in E_old): continue
        if kind == 'T' and col0['x'] == col0['y']: continue      # xy was an edge of the old graph
        if kind != 'T' and col0['q'] == col0['r']: continue      # qr was an edge of the old graph
        if kind != 'HK4' and False: pass
        if any(bad([col0[v] for v in cy]) for cy in oldcheck): continue
        if kind == 'HK4' and len(set(oc)) < 4: continue
        if kind == 'T' and False: pass
        nbase += 1
        sols = []
        for nc in itertools.product(range(4), repeat=len(free)):
            col = dict(col0); col.update(zip(free, nc))
            for v, src in fixed.items(): col[v] = col[src]
            if any(col[u] == col[v] for u, v in E): continue
            if any(len({col[v] for v in f}) > 3 for f in faces): continue
            if any(bad([col[v] for v in cy]) for cy in newC4): continue
            sols.append(col)
        for kindp, fi, i in placements:
            f = faces[fi]
            ok = False
            for col in sols:
                cnt = {}
                for v in f: cnt[col[v]] = cnt.get(col[v], 0) + 1
                if kindp == 'd':
                    c1, c2 = f[i], f[(i + 1) % 5]; opp = f[(i + 3) % 5]
                    if cnt[col[opp]] == 1: continue                       # F1
                    third = ({col[v] for v in f} - {col[c1], col[c2]})
                    good = True
                    for r in (adj[c1] & adj[c2]) - set(f):                # F2
                        if col[r] not in third and OPP(col[c1], col[c2]): good = False
                    if good: ok = True; break
                else:
                    c1, c3 = f[i], f[(i + 2) % 5]
                    if col[c1] == col[c3]: continue                       # E1
                    C4c, _ = cycles4(E + [(c1, c3)])
                    if any(bad([col[v] for v in cy]) for cy in C4c
                           if any({cy[k], cy[(k + 1) % 4]} == {c1, c3} for k in range(4))): continue   # E2
                    ok = True; break
            if not ok:
                failures += 1; print('FAIL', kind, col0, kindp, f, i)
    print(kind, 'base colourings', nbase, 'placements', len(placements), 'failures', failures)

for k in ('T', 'H', 'HK4'): run(k)
