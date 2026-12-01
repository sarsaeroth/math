"""Generate LemmaFK4.lean: Lemma F on the two K4-based graphs (TW1 on K4, Havel's H1),
in each of their 6 plane embeddings (2 + 4 gadget flips), as in work/lemmaF_k4base.py.

Self-contained (networkx + pysat).  Witness colourings are found by SAT and are hints only;
Lean re-checks everything by `decide +kernel`.
usage: .venv/bin/python gen_lemmaF_k4.py OUT.lean
"""
import sys, itertools
import networkx as nx
from pysat.solvers import Minisat22

H0 = [('a','b'),('a','c'),('b','c'),('a','d'),('d','e'),('d','f'),('e','f'),
      ('q','e'),('q','b'),('r','f'),('r','c')]

def subst(G, x, y):
    n = max(G) + 1
    names = {'q': x, 'r': y}
    for k, v in enumerate('abcdef'): names[v] = n + k
    H = G.copy(); H.remove_edge(x, y)
    H.add_edges_from((names[s], names[t]) for s, t in H0)
    return H, set(names[v] for v in 'abcdef')

def flip(emb, inner, q, r):
    E = nx.PlanarEmbedding()
    rot = {v: list(emb.neighbors_cw_order(v)) for v in emb}
    for v in inner: rot[v] = rot[v][::-1]
    for t in (q, r):
        L = rot[t]; m = sum(1 for u in L if u in inner); n = len(L)
        k = next(i for i in range(n) if L[i] in inner and L[i - 1] not in inner)
        block = [L[(k + j) % n] for j in range(m)]
        for j, u in enumerate(reversed(block)): L[(k + j) % n] = u
    for v in rot:
        prev = None
        for u in rot[v]:
            E.add_half_edge_cw(v, u, prev) if prev is not None else E.add_half_edge_first(v, u)
            prev = u
    E.check_structure()
    return E

def faces_of(E):
    seen, out = set(), []
    for u, v in sorted(E.edges()):
        if (u, v) not in seen: out.append(E.traverse_face(u, v, mark_half_edges=seen))
    return out

BAD = [tuple((s + d * i) % 4 for i in range(4)) for s in range(4) for d in (1, -1)]

def four_cycles(adj):
    out = set()
    for a in adj:
        for b, d in itertools.combinations(adj[a], 2):
            for c in adj[b] & adj[d]:
                if c != a: out.add((a, b, c, d))
    return out

def adjof(G, chord=None):
    adj = {v: set(G[v]) for v in G}
    if chord:
        adj[chord[0]].add(chord[1]); adj[chord[1]].add(chord[0])
    return adj

def good(adj, col):
    for a, b, c, d in four_cycles(adj):
        if c in adj[a] and d in adj[b]: continue
        if (col[a], col[b], col[c], col[d]) in BAD: return False
    return True

def face_ok(G, F, col):
    adj = adjof(G)
    return (all(col[u] != col[v] for u, v in G.edges()) and good(adj, col)
            and all(len({col[v] for v in f}) <= 3 for f in F))

def pl_d(G, f, i, col):
    L = len(f); c1, c2 = f[i], f[(i + 1) % L]
    if L == 5:
        o = f[(i + 3) % 5]
        if sum(1 for v in f if col[v] == col[o]) < 2: return False
    fc = {col[v] for v in f}
    for r in (set(G[c1]) & set(G[c2])) - set(f):
        if (col[c1] - col[c2]) % 4 == 2 and col[r] not in fc: return False
    return True

def pl_e(G, f, i, col):
    c1, c3 = f[i], f[(i + 2) % 5]
    return col[c1] != col[c3] and good(adjof(G, (c1, c3)), col)

def valid_e(G, f, i):
    return len(f) == 5 and set(G[f[i]]) & set(G[f[(i + 2) % 5]]) == {f[(i + 1) % 5]}

def sat(G, F, kind, f, i):
    n = G.number_of_nodes(); x = lambda v, c: 1 + 4 * v + c
    top = [4 * n + 1]
    def new():
        top[0] += 1; return top[0]
    s = Minisat22()
    chord = (f[i], f[(i + 2) % 5]) if kind == 'e' else None
    for v in G:
        s.add_clause([x(v, c) for c in range(4)])
        for c in range(4):
            for d in range(c + 1, 4): s.add_clause([-x(v, c), -x(v, d)])
    for u, v in G.edges():
        for c in range(4): s.add_clause([-x(u, c), -x(v, c)])
    for adj in [adjof(G)] + ([adjof(G, chord)] if chord else []):
        for a, b, c, d in four_cycles(adj):
            if c in adj[a] and d in adj[b]: continue
            for pat in BAD: s.add_clause([-x(w, k) for w, k in zip((a, b, c, d), pat)])
    for g in F:
        sel = [new() for k in range(4)]
        for k in range(4):
            for v in g: s.add_clause([-sel[k], -x(v, k)])
        s.add_clause(sel)
    L = len(f)
    if kind == 'd':
        c1, c2 = f[i], f[(i + 1) % L]
        if L == 5:
            o = f[(i + 3) % 5]
            for k in range(4): s.add_clause([-x(o, k)] + [x(v, k) for v in f if v != o])
        others = [v for v in f if v not in (c1, c2)]
        for r in (set(G[c1]) & set(G[c2])) - set(f):
            for a, b in [(0, 2), (2, 0), (1, 3), (3, 1)]:
                for k in range(4):
                    s.add_clause([-x(c1, a), -x(c2, b), -x(r, k)] + [x(v, k) for v in others])
    else:
        for k in range(4): s.add_clause([-x(chord[0], k), -x(chord[1], k)])
    ok = s.solve()
    if not ok: return None
    m = set(l for l in s.get_model() if l > 0)
    return {v: next(c for c in range(4) if x(v, c) in m) for v in G}

K4 = nx.complete_graph(4)
TW, g1 = subst(K4, 0, 1)
H1, g2 = subst(TW, 2, 3)
graphs = [('tw1', TW, [(g1, 0, 1)]), ('h1', H1, [(g1, 0, 1), (g2, 2, 3)])]

out = []
def emit(s=''): out.append(s)
total = {'d': 0, 'e': 0}
emb_data = []
for name, G, gadgets in graphs:
    ok, emb = nx.check_planarity(G)
    n = G.number_of_nodes()
    for mask in itertools.product((0, 1), repeat=len(gadgets)):
        E = emb
        for m, (inner, q, r) in zip(mask, gadgets):
            if m: E = flip(E, inner, q, r)
        F = faces_of(E)
        codes, assign = [], {}
        cols = []
        pls = [('d', fi, i) for fi, f in enumerate(F) for i in range(len(f))]
        pls += [('e', fi, i) for fi, f in enumerate(F) if len(f) == 5 for i in range(5) if valid_e(G, f, i)]
        for kind, fi, i in pls:
            f = F[fi]; total[kind] += 1
            chk = pl_d if kind == 'd' else pl_e
            hit = next((j for j, c in enumerate(cols) if chk(G, f, i, c)), None)
            if hit is None:
                c = sat(G, F, kind, f, i)
                assert c is not None, ('FAIL', name, mask, kind, f, i)
                assert face_ok(G, F, c) and chk(G, f, i, c)
                cols.append(c); hit = len(cols) - 1
            assign[(kind, fi, i)] = hit
        emb_data.append((name, mask, n, G, F, cols, assign, pls))
        print(name, mask, 'faces', [len(f) for f in F], 'placements', len(pls), 'witnesses', len(cols), file=sys.stderr)
print('placements', total, file=sys.stderr)

def code(c, n): return sum(c[v] * 4 ** v for v in range(n))

HDR = """import LemmaFK4Defs
import HavelH1

/-!
# Lemma F on the `K₄`-based graphs (generated data and kernel checks)

Generated by `scripts/gen_lemmaF_k4.py`. The graphs are `𝒯₁` on `K₄`
(`tw1G`, 10 vertices: `K₄ = 0…3`, edge `01` replaced by `H₀` with `a…f = 4…9`) and Havel's
`H₁` (`h1G`, 16 vertices: additionally `23` replaced by `H₀` with `a…f = 10…15`).
`tw1G_iso`, `h1G_iso` identify them with `tw1K4` and `havelH1` of `HavelH1`.

Faces: networkx's embedding and all flips of the quasi-edge gadgets across their 2-cuts
(2 embeddings of `tw1G`, 4 of `h1G`), exactly as in `scripts/lemmaF_k4base.py`; each face list
is certified by `IsFaceSystem` (darts once each, Euler). Witness colourings were found by
SAT and are hints only; every check is `decide +kernel`.

Main results: `lemmaF_tw1K4`, `lemmaF_havelH1`.
-/

set_option linter.style.longLine false
set_option maxRecDepth 100000

namespace WRPlanar.LemmaFK4

open WRPlanar

/-- `quasiEdge` has decidable adjacency. -/
instance quasiEdgeDecAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (q r : V) :
    DecidableRel (quasiEdge G q r).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (G.Adj u v ∧ ¬ (u = q ∧ v = r) ∧ ¬ (u = r ∧ v = q)))
  | .inl u, .inr i => inferInstanceAs (Decidable ((u = q ∧ (i = 1 ∨ i = 4)) ∨ (u = r ∧ (i = 2 ∨ i = 5))))
  | .inr i, .inl u => inferInstanceAs (Decidable ((u = q ∧ (i = 1 ∨ i = 4)) ∨ (u = r ∧ (i = 2 ∨ i = 5))))
  | .inr i, .inr j => inferInstanceAs (Decidable (h0Adj i j))
"""
emit(HDR)
masks = {}
for name, G in (('tw1', TW), ('h1', H1)):
    n = G.number_of_nodes()
    el = ', '.join(f'({u}, {v})' for u, v in sorted(tuple(sorted(e)) for e in G.edges()))
    ms = [sum(2 ** v for v in G[u]) for u in range(n)]
    emit(f'/-- Edge list of `{name}G` (`{n}` vertices, `{G.number_of_edges()}` edges). -/')
    emit(f'def {name}E : List (Fin {n} × Fin {n}) := [{el}]')
    emit(f'/-- Neighbourhood bitmasks of `{name}G`. -/')
    emit(f'def {name}M : List ℕ := [{", ".join(map(str, ms))}]')
    emit(f'/-- The graph `{name}G` on `Fin {n}`. -/')
    emit(f'def {name}G : SimpleGraph (Fin {n}) := maskGraph {name}M')
    emit(f'instance : DecidableRel {name}G.Adj := inferInstanceAs (DecidableRel (maskGraph (n := {n}) {name}M).Adj)')
    emit(f'theorem {name}G_adj_iff : ∀ u v : Fin {n}, {name}G.Adj u v ↔ (u, v) ∈ {name}E ∨ (v, u) ∈ {name}E := by')
    emit('  decide +kernel')
    emit()
emit('/-- `Fin 4 ⊕ Fin 6 → Fin 10`: `K₄` vertices, then `a…f`. -/')
emit('def toTW : Fin 4 ⊕ Fin 6 → Fin 10')
emit('  | .inl u => Fin.castLE (by decide) u')
emit('  | .inr i => Fin.natAdd 4 i')
emit('/-- `(Fin 4 ⊕ Fin 6) ⊕ Fin 6 → Fin 16`. -/')
emit('def toH1 : (Fin 4 ⊕ Fin 6) ⊕ Fin 6 → Fin 16')
emit('  | .inl u => Fin.castLE (by decide) (toTW u)')
emit('  | .inr i => Fin.natAdd 10 i')
emit()
emit('/-- `tw1G` is `tw1K4` (`HavelH1`), relabelled by the bijection `toTW`. -/')
emit('theorem tw1G_iso : Function.Bijective toTW ∧ ∀ u v, tw1K4.Adj u v ↔ tw1G.Adj (toTW u) (toTW v) := by')
emit('  refine ⟨?_, ?_⟩')
emit('  · rw [Fintype.bijective_iff_injective_and_card]; exact ⟨by decide, rfl⟩')
emit('  · unfold tw1K4; decide +kernel')
emit()
emit('/-- `h1G` is Havel\'s `H₁` (`havelH1`), relabelled by the bijection `toH1`. -/')
emit('theorem h1G_iso : Function.Bijective toH1 ∧ ∀ u v, havelH1.Adj u v ↔ h1G.Adj (toH1 u) (toH1 v) := by')
emit('  refine ⟨?_, ?_⟩')
emit('  · rw [Fintype.bijective_iff_injective_and_card]; exact ⟨by decide, rfl⟩')
emit('  · unfold havelH1 tw1K4; decide +kernel')
emit()
alltags = {'tw1': [], 'h1': []}
for name, mask, n, G, F, cols, assign, pls in emb_data:
    tag = name + 'F' + ''.join(map(str, mask))
    alltags[name].append(tag)
    emit(f'/-- Faces of `{name}G` in the embedding with gadget flips `{mask}`. -/')
    emit(f'def {tag} : List (List (Fin {n})) := [' + ', '.join('[' + ', '.join(map(str, f)) + ']' for f in F) + ']')
    emit(f'/-- Witness colourings for `{tag}` (base-4 codes, digit `v` = colour of `v`). -/')
    emit(f'def {tag}W : List ℕ := [' + ', '.join(str(code(c, n)) for c in cols) + ']')
    nf = len(F)
    tbl = [[assign.get(('d', fi, i), 0) for i in range(5)] for fi in range(nf)]
    tbl += [[assign.get(('e', fi, i), 0) for i in range(5)] for fi in range(nf)]
    flat = [x for row in tbl for x in row]
    emit(f'/-- Witness index for each placement: `5 fi + i` for (d), `5 (|F| + fi) + i` for (e). -/')
    emit(f'def {tag}A : List ℕ := [' + ', '.join(map(str, flat)) + ']')
    emit()
    emit(f'theorem {tag}_faces : IsFaceSystem {name}G {tag} := by decide +kernel')
    for j in range(len(cols)):
        emit(f'theorem {tag}_W{j} : FaceOK {name}G {tag} (decodeN ({tag}W.getD {j} 0)) := by decide +kernel')
    emit(f'theorem {tag}_L : ∀ j < {tag}W.length, FaceOK {name}G {tag} (decodeN ({tag}W.getD j 0)) := by')
    emit(f'  intro j hj')
    emit(f'  have h : {tag}W.length = {len(cols)} := rfl')
    emit(f'  rw [h] at hj')
    emit(f'  interval_cases j')
    emit(f'  exacts [' + ', '.join(f'{tag}_W{j}' for j in range(len(cols))) + ']')
    emit(f'theorem {tag}_D : CoverD {name}G {tag} {tag}W {tag}A := by decide +kernel')
    emit(f'theorem {tag}_E : CoverE {name}G {tag} {tag}W {tag}A := by decide +kernel')
    emit(f'/-- Lemma F for `{name}G` in the embedding `{tag}`. -/')
    emit(f'theorem lemmaF_{tag} : IsFaceSystem {name}G {tag} ∧ K4BaseGoal {name}G {tag} :=')
    emit(f'  ⟨{tag}_faces, goal_of_cover _ _ _ _ {tag}_L {tag}_D {tag}_E⟩')
    emit()
emit('/-- **Lemma F, `𝒯₁` on `K₄`**, in both plane embeddings (gadget unflipped / flipped):')
emit('the faces form a spherical face system, and every placement (d) and every valid placement')
emit('(e) is realized by a proper, good, face-tame colouring with (F1, F2), resp. (E1, E2). -/')
emit('theorem lemmaF_tw1K4 : ∀ F ∈ [' + ', '.join(alltags['tw1']) + '], IsFaceSystem tw1G F ∧ K4BaseGoal tw1G F := by')
emit('  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]')
emit('  exact ⟨' + ', '.join(f'lemmaF_{t}' for t in alltags['tw1']) + '⟩')
emit()
emit('/-- **Lemma F, Havel\'s `H₁`**, in all four embeddings (each gadget unflipped / flipped). -/')
emit('theorem lemmaF_havelH1 : ∀ F ∈ [' + ', '.join(alltags['h1']) + '], IsFaceSystem h1G F ∧ K4BaseGoal h1G F := by')
emit('  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]')
emit('  exact ⟨' + ', '.join(f'lemmaF_{t}' for t in alltags['h1']) + '⟩')
emit()
emit('end WRPlanar.LemmaFK4')
open(sys.argv[1], 'w').write('\n'.join(out) + '\n')
