"""Exhaustive local check for tip-created chord placements (the gap case of Lemma F).
Model T or H as in lemmaF_local.py; a 3-vertex v on a 5-face f (all neighbours in the model) is patched:
v is replaced by tips t (between its face-neighbours u1,u2), t' (u2,u3), t'' (u3,u1). Tips t',t'' get c(v);
t gets c(v), or (Lemma D', when c(u1)=c(u2)) any colour != c(u1). The chord joins t to the face vertex c1 at
distance 2 from t through u1 (or u2); it is tip-created when c1 is also adjacent to u3 and post-patch the only
common neighbour of c1 and t is u1. Need: proper, all faces of the model (with v -> tips) <= 3 colours, new
4-cycles not bad, c(c1) != c(t), and no bad 4-cycle through the chord."""
import itertools
from lemmaF_local import model, cycles4, bad

def check(kind):
    old, new, E_old, E_new, faces, fixed, oldcheck = model(kind)
    E = E_old + E_new
    _, adj = cycles4(E)
    deg3 = [v for v in adj if len(adj[v]) == 3 and (v in new or kind == 'T' and v == 'y')]
    cases = []
    for f in faces:
        for j, v in enumerate(f):
            if v not in deg3: continue
            u1, u2 = f[j - 1], f[(j + 1) % 5]
            u3 = (adj[v] - {u1, u2}).pop()
            for side in (0, 1):
                ua = u1 if side == 0 else u2; ub = u2 if side == 0 else u1
                c1 = f[(j - 2) % 5] if side == 0 else f[(j + 2) % 5]
                if u3 in adj[c1] and ub not in adj[c1]:
                    cases.append((f, v, ua, ub, u3, c1))
    nb = fails = 0
    free = [v for v in new if v not in fixed]
    for oc in itertools.product(range(4), repeat=len(old)):
        col0 = dict(zip(old, oc))
        if any(col0[u] == col0[v] for u, v in E_old): continue
        if kind == 'T' and col0['x'] == col0['y']: continue
        if kind != 'T' and col0['q'] == col0['r']: continue
        if any(bad([col0[v] for v in cy]) for cy in oldcheck): continue
        nb += 1
        for f, v, ua, ub, u3, c1 in cases:
            # post-patch model: remove v, add tips
            E2 = [(p, q) for p, q in E if v not in (p, q)] + [('t', ua), ('t', ub), ('t1', ub), ('t1', u3), ('t2', u3), ('t2', ua)]
            faces2 = [list(g) for g in faces]
            # faces of the model containing v but not f: rename v by the tip between its two face-neighbours there
            for g in faces2:
                if v in g:
                    k = g.index(v); p, q = g[k - 1], g[(k + 1) % len(g)]
                    g[k] = 't' if {p, q} == {ua, ub} else ('t1' if {p, q} == {ub, u3} else 't2')
            C4b, _ = cycles4(E2)
            C4c, _ = cycles4(E2 + [(c1, 't')])
            chordC = [cy for cy in C4c if any({cy[k], cy[(k + 1) % 4]} == {c1, 't'} for k in range(4))]
            newC = [cy for cy in C4b if set(cy) & (set(new) | {'t', 't1', 't2'})]
            ok = False
            for nc in itertools.product(range(4), repeat=len(free)):
                col = dict(col0); col.update(zip(free, nc))
                for w, src in fixed.items(): col[w] = col[src]
                if any(col[p] == col[q] for p, q in E): continue
                tips = [col[v]] + ([k for k in range(4) if k != col[ua]] if col[ua] == col[ub] else [])
                for ct in tips:
                    cc = dict(col); cc['t'] = ct; cc['t1'] = cc['t2'] = col[v]; del cc[v]
                    if any(cc[p] == cc[q] for p, q in E2): continue
                    if any(len({cc[w] for w in g}) > 3 for g in faces2): continue
                    if any(bad([cc[w] for w in cy]) for cy in newC): continue
                    if cc[c1] == cc['t']: continue
                    if any(bad([cc[w] for w in cy]) for cy in chordC): continue
                    ok = True; break
                if ok: break
            if not ok: fails += 1; print('FAIL', kind, col0, f, v, c1)
    print(kind, 'tip-created chord cases', len(cases), 'base colourings', nb, 'failures', fails)

for k in ('T', 'H'): check(k)
