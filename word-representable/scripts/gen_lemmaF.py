"""Generate witness tables for MathFormal/WRPlanar/LemmaF.lean.
Mirrors the Lean definitions (LocalOK, PlacementD, ValidChord, ChordOK, TipOK) exactly;
the tables only supply witnesses, Lean re-checks everything by `decide +kernel`.
Models follow scripts/lemmaF_local.py and scripts/lemmaF_tip.py."""
import itertools, sys

def cycpat(k):
    k0 = k[0]
    return (k[1] == (k0+1) % 4 and k[2] == (k0+2) % 4 and k[3] == (k0+3) % 4) or \
           (k[1] == (k0+3) % 4 and k[2] == (k0+2) % 4 and k[3] == (k0+1) % 4)

class Model:
    def __init__(s, n, E, new, faces):
        s.n, s.E, s.new, s.faces = n, E, new, faces
        s.A = [[False]*n for _ in range(n)]
        for u, v in E: s.A[u][v] = s.A[v][u] = True
    def adj(s, u, v): return s.A[u][v]

def local_ok(M, col):
    n = M.n
    for u in range(n):
        for v in range(n):
            if M.adj(u, v) and col[u] == col[v]: return False
    for f in M.faces:
        if len({col[v] for v in f}) > 3: return False
    for a in range(n):
        for b in range(n):
            if not M.adj(a, b): continue
            for c in range(n):
                if not M.adj(b, c): continue
                for d in range(n):
                    if M.adj(c, d) and M.adj(d, a) and (M.new(a) or M.new(b) or M.new(c) or M.new(d)):
                        if cycpat([col[a], col[b], col[c], col[d]]): return False
    return True

def placement_d(M, col, f, i):
    F = M.faces[f]; c1, c2, opp = F[i], F[(i+1) % 5], F[(i+3) % 5]
    if sum(1 for j in range(5) if col[F[j]] == col[opp]) < 2: return False
    pal = {col[v] for v in F}
    for r in range(M.n):
        if M.adj(r, c1) and M.adj(r, c2) and r not in F:
            if not (col[r] in pal or (col[c1] - col[c2]) % 4 != 2): return False
    return True

def valid_chord(M, f, i):
    F = M.faces[f]; c1, c2, c3 = F[i], F[(i+1) % 5], F[(i+2) % 5]
    return all(r == c2 for r in range(M.n) if M.adj(c1, r) and M.adj(c3, r)) and (M.new(c1) or M.new(c3))

def chord_ok(M, col, c1, c3):
    if col[c1] == col[c3]: return False
    ap = lambda x, y: M.adj(x, y) or {x, y} == {c1, c3}
    for u in range(M.n):
        if not ap(c3, u): continue
        for v in range(M.n):
            if ap(u, v) and ap(v, c1) and cycpat([col[c1], col[c3], col[u], col[v]]): return False
    return True

def placement_e(M, col, f, i):
    F = M.faces[f]
    return chord_ok(M, col, F[i], F[(i+2) % 5])

# ---- model T: x y w w2 a b z = 0..6
TE = [(0,2),(0,3),(1,2),(1,3),(0,4),(0,5),(4,5),(4,6),(5,6),(6,1)]
T = Model(7, TE, lambda u: u >= 4, [[0,4,6,1,2],[0,5,6,1,3]])
def colT(b, nc): return [b[0], b[1], b[2], b[3], nc[0], nc[1], b[0]]
def admT(b):
    cx, cy, cw, cw2 = b
    return cx != cw and cx != cw2 and cy != cw and cy != cw2 and cx != cy and not cycpat([cx, cw, cy, cw2])
# ---- model H: q r w1 w2 a b c d e f = 0..9
HE = [(0,2),(0,3),(1,2),(1,3),(4,5),(4,6),(5,6),(4,7),(7,8),(7,9),(8,9),(0,8),(0,5),(1,9),(1,6)]
H = Model(10, HE, lambda u: u >= 4, [[4,5,0,8,7],[4,6,1,9,7],[0,5,6,1,2],[0,8,9,1,3]])
def colH(b, nc): return list(b) + list(nc)
def admH(b):
    cq, cr, c1, c2 = b
    return cq != c1 and cq != c2 and cr != c1 and cr != c2 and cq != cr and not cycpat([cq, c1, cr, c2])

def code(nc): return sum(c * 4**j for j, c in enumerate(nc))

def cover(M, colf, b, k):
    """All LocalOK colourings; greedy set cover of the placements. Returns (codes, ix)."""
    nf = len(M.faces)
    sols = [nc for nc in itertools.product(range(4), repeat=k) if local_ok(M, colf(b, nc))]
    pls = []
    for kind in 'de':
        for f in range(nf):
            for i in range(5):
                if kind == 'e' and not valid_chord(M, f, i): pls.append(None); continue
                ok = {nc for nc in sols if (placement_d if kind == 'd' else placement_e)(M, colf(b, nc), f, i)}
                if not ok: sys.exit('FAIL %s %s %d %d' % (b, kind, f, i))
                pls.append(ok)
    chosen = []
    todo = [j for j, p in enumerate(pls) if p is not None]
    while todo:
        best = max(sols, key=lambda nc: sum(1 for j in todo if nc in pls[j]))
        chosen.append(best)
        todo = [j for j in todo if best not in pls[j]]
    ix = [0 if p is None else next(t for t, nc in enumerate(chosen) if nc in p) for p in pls]
    return [code(nc) for nc in chosen], ix

# ---- tip configurations for model T: (v, ua, ub, u3, c1); faces renamed
TIPS = [(6, 4, 1, 5, 0), (1, 2, 6, 3, 0), (6, 5, 1, 4, 0), (1, 3, 6, 2, 0)]
def post_model(cfg):
    v, ua, ub, u3, c1 = cfg
    E = [(p, q) for p, q in TE if v not in (p, q)] + [(7, ua), (7, ub), (8, ub), (8, u3), (9, u3), (9, ua)]
    faces = []
    for F in T.faces:
        G = list(F)
        if v in G:
            k = G.index(v); p, q = G[k-1], G[(k+1) % 5]
            G[k] = 7 if {p, q} == {ua, ub} else (8 if {p, q} == {ub, u3} else 9)
        faces.append(G)
    return Model(10, E, lambda u: u >= 4, faces)
def tip_wit(b):
    out = []
    for cfg in TIPS:
        v, ua, ub, u3, c1 = cfg
        P = post_model(cfg)
        w = None
        for nc in itertools.product(range(4), repeat=2):
            col = colT(b, nc)
            if not all(col[p] != col[q] for p, q in TE): continue
            for ct in range(4):
                if not (ct == col[v] or (col[ua] == col[ub] and ct != col[ua])): continue
                cc = col + [ct, col[v], col[v]]
                if local_ok(P, cc) and chord_ok(P, cc, c1, 7): w = (nc[0], nc[1], ct); break
            if w: break
        if w is None: sys.exit('TIP FAIL %s %s' % (b, cfg))
        out.append(code(w))
    return out

def bases(adm): return [b for b in itertools.product(range(4), repeat=4) if adm(b)]

# ---------------- Lean output ----------------
def nm(b): return '_'.join(map(str, b))

def dispatch(name, goal, adm_name, prefix, bs):
    lines = [f'theorem {name} : ∀ a b c d : Fin 4, {adm_name} a b c d → {goal} := by',
             '  intro a b c d h',
             '  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d',
             '  all_goals first | exact absurd h (by decide) | skip',
             '  exacts [' + ', '.join(f'{prefix}{nm(b)}' for b in bs) + ']']
    return '\n'.join(lines)

HDR = '''import MathFormal.WRPlanar.LemmaF

/-! Generated by `scripts/gen_lemmaF.py`: {what}.
One lemma per admissible base colouring; the lists are witness hints only, every
condition is checked by `decide +kernel`. -/

set_option linter.style.longLine false

namespace WRPlanar.LemmaF
'''

def gen_model(fname, what, M, colf, adm, k, modelname, colname, admname, prefix, final, doc):
    bs = bases(adm)
    out = [HDR.format(what=what)]
    for b in bs:
        codes, ix = cover(M, colf, b, k)
        a = ' '.join(map(str, b))
        out.append(f'theorem {prefix}{nm(b)} : BaseGoal {modelname} ({colname} {a}) :=\n'
                   f'  baseGoal_of_cover _ _ {codes} {ix}\n'
                   f'    (by decide +kernel) (by decide +kernel) (by decide +kernel)\n')
    out.append(doc)
    out.append(dispatch(final, f'BaseGoal {modelname} ({colname} a b c d)', admname, prefix, bs))
    out.append('\nend WRPlanar.LemmaF\n')
    open(fname, 'w').write('\n'.join(out))

def gen_tip(fname):
    bs = bases(admT)
    out = [HDR.format(what='tip-created chords in model T')]
    for b in bs:
        ws = tip_wit(b)
        a = ' '.join(map(str, b))
        out.append(f'theorem tip_{nm(b)} : TipGoal {a} :=\n  tipGoal_of {ws} (by decide +kernel)\n')
    out.append('''/-- **Lemma F, tip-created chords (model T).** For every admissible base colouring and each
of the four tip-created chord configurations `tipCfg k` there are colours of `a, b` and of
the tip `t` (`c v`, or by Lemma D′ any colour `≠ c u_a` when `c u_a = c u_b`) such that the
pre-patch colouring is proper, the post-patch model is `LocalOK`, and the chord `c₁ t`
satisfies (E1) and (E2). -/''')
    out.append(dispatch('lemmaF_tip', 'TipGoal a b c d', 'AdmT', 'tip_', bs))
    out.append('\nend WRPlanar.LemmaF\n')
    open(fname, 'w').write('\n'.join(out))

if __name__ == '__main__':
    import os
    D = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean') + '/'
    gen_model(D + 'LemmaFDiamond.lean', 'diamond expansion (model T)', T, colT, admT, 2, 'modelT', 'colT', 'AdmT', 'diamond_', 'lemmaF_diamond',
              '''/-- **Lemma F, local lemma for diamond expansions (model T).** For every admissible base
colouring of `x, y, w, w₂`: every edge placement (d) on a new face is realized by colours of
`a, b` (with `c z = c x`) satisfying `LocalOK`, (F1) and (F2), and every valid chord
placement (e) by colours satisfying `LocalOK`, (E1) and (E2). -/''')
    gen_model(D + 'LemmaFQuasi.lean', 'quasi-edge (model H)', H, colH, admH, 6, 'modelH', 'colH', 'AdmH', 'quasi_', 'lemmaF_quasiEdge',
              '''/-- **Lemma F, local lemma for quasi-edges (model H).** As `lemmaF_diamond`, for the
quasi-edge model with its four new faces and six new colours. -/''')
    gen_tip(D + 'LemmaFTip.lean')
