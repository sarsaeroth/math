# Emit Lean modules for a case with the bitmask checker (CertBits.lean / CertCompleteB.lean).
# Usage: emitB.py CASE
import sys, pickle, json, os
import os
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.environ.get("CERT_DATA", HERE)
sys.set_int_max_str_digits(0)
sys.path.insert(0, HERE)
from gen import canon
from certs import make_cert, topsum
from emit import build, toL, sub, bound_of
sys.path.insert(0, os.path.join(HERE, '..', 'checks'))
from common import g as gk
OUT = os.path.join(HERE, '..', '..', 'lean')
WCAP = 1200      # witnesses per chunk theorem
PCAP = 250       # parents per chunk theorem
CCAP = 16
PART = 64        # chunk theorems per module
DMAX = 11

def mask(F): return sum(1 << v for v in F)
def bits(m): return [v for v in range(32) if m >> v & 1]
def one1(d): return d != 0 and d & (d - 1) == 0
def dif1(a, b): return one1(a ^ (a & b))
def subM(a, b): return a & b == a
def e2M(Y): return sum(sum(1 for b in Y if dif1(a, b)) for a in Y)
def orAll(Y):
    r = 0
    for a in Y: r |= a
    return r
def bitLen(a): return a.bit_length()
def freshM(Y): return bitLen(orAll(Y))

def cands(thr2, Y):
    e2 = e2M(Y); m = freshM(Y); out = []
    for F in Y:
        for x in range(m):
            if not F >> x & 1: continue
            G = F ^ (1 << x)
            NG = [b for b in Y if subM(G, b)]
            DG = [b for b in Y if dif1(G, b)]
            if e2 + 2 * (len(NG) + len(DG)) < thr2: continue
            for w in range(m + 1):
                if G >> w & 1: continue
                H = G | (1 << w)
                if H in NG: continue
                if thr2 <= e2 + 2 * (len(NG) + sum(1 for b in DG if b >> w & 1)):
                    out.append(H)
    return out

def lt_tree(T):
    if T[0] == 'em': return '.em'
    if T[0] == 'lf': return '(.lf [' + ','.join(map(str, T[1])) + '])'
    return f'(.nd {lt_tree(T[1])} {lt_tree(T[2])})'

def tree_defs(L, name, T, n):
    if n <= 128:
        L.append(f'def {name} : BM := {lt_tree(T)}\n'); return
    names = {}
    def top(node, depth):
        if node[0] != 'nd' or depth == 7:
            nm = f'{name}_s{len(names)}'; names[nm] = node; return nm
        return f'(.nd {top(node[1], depth + 1)} {top(node[2], depth + 1)})'
    e = top(T, 0)
    for nm, node in names.items():
        L.append(f'def {nm} : BM := {lt_tree(node)}\n')
    L.append(f'def {name} : BM := {e}\n')

def lcert(c):
    Q, Y, A, B = c
    li = lambda x: str(x) if x >= 0 else f'({x})'
    la = '[' + ','.join(f'({a},[' + ','.join(map(li, u)) + '])' for a, u in A) + ']'
    lb = '[' + ','.join(f'({b},[' + ','.join(map(li, w)) + '])' for b, w in B) + ']'
    return f'⟨{Q},{Y},{la},{lb}⟩'

def main(name):
    d = pickle.load(open(f'{DATA}/{name}.pkl', 'rb'))
    k, t, kind, targets, thr = d['k'], d['t'], d['kind'], d['targets'], d['thr']
    levels = d['levels']; fmax = max(targets)
    M = f'CertM{name}'
    ml = [None] + [[sorted(mask(F) for F in Z) for Z in levels[f]] for f in range(1, fmax + 1)]
    idx = [None] + [{Z: i for i, Z in enumerate(levels[f])} for f in range(1, fmax + 1)]
    trees = [None] + [build(list(enumerate(ml[f]))) for f in range(1, fmax + 1)]
    for f in range(1, fmax + 1):
        assert all(len(Z) == f and orAll(Z) < 2 ** 32 for Z in ml[f])
    modules = []
    hdr = 'import MathFormal.Simplicial.CertBits\n\nset_option Elab.async false\nset_option maxHeartbeats 0\n\nnamespace Simplicial.Cert.' + M + '\n\nopen Simplicial.Cert\n'
    # trees module
    L = [hdr]
    for f in range(1, fmax + 1):
        tree_defs(L, f'T{f}', trees[f], len(ml[f]))
    L.append(f'end Simplicial.Cert.{M}\n')
    open(f'{OUT}/{M}T.lean', 'w').write('\n'.join(L)); modules.append(f'{M}T')
    stats = {}
    levelinfo = {}
    nW = 0
    for f in range(2, fmax + 1):
        thr2 = 2 * thr[f]
        par_tree = trees[f - 1]
        # witnesses per parent (mask order)
        wit = {}
        for Z in ml[f - 1]:
            Zt = tuple(sorted(tuple(bits(F)) for F in Z))
            ws = []
            for H in cands(thr2, Z):
                X = [tuple(bits(F)) for F in [H] + Z]
                c, lab = canon(tuple(sorted(X)))
                i = idx[f][c]
                Mv = freshM(Z) + 1
                used = set(lab.values())
                free = [x for x in range(32) if x not in used]
                sig = {}
                for v in range(Mv):
                    sig[v] = lab[v] if v in lab else free.pop(0)
                img = sorted(sum(1 << sig[v] for v in bits(F)) for F in [H] + Z)
                assert img == ml[f][i], (name, f)
                P = sum(sig[v] * 32 ** v for v in range(Mv))
                ws.append(i + (1 << 20) * P)
            wit[tuple(Z)] = ws
        nW += sum(len(w) for w in wit.values())
        dd = 0
        while dd < DMAX:
            mx = max((sum(len(wit[tuple(Z)]) for Z in toL(sub(par_tree, dd, c))),
                      len(toL(sub(par_tree, dd, c)))) for c in range(1 << dd))
            if mx[0] <= WCAP and mx[1] <= PCAP: break
            dd += 1
        nch = 1 << dd
        parts = [(lo, min(lo + PART, nch)) for lo in range(0, nch, PART)]
        # data modules (one per part)
        for j, (lo, hi) in enumerate(parts):
            L = [hdr]
            for c in range(lo, hi):
                rows = ['[' + ','.join(map(str, wit[tuple(Z)])) + ']' for Z in toL(sub(par_tree, dd, c))]
                L.append(f'def W{f}_{c} : List (List ℕ) := [' + ',\n  '.join(rows) + ']\n')
            L.append(f'end Simplicial.Cert.{M}\n')
            open(f'{OUT}/{M}D{f}_{j}.lean', 'w').write('\n'.join(L)); modules.append(f'{M}D{f}_{j}')
        levelinfo[f] = (dd, parts, thr2)
        stats[f] = (len(ml[f - 1]), sum(len(w) for w in wit.values()), nch)
        print(name, f, stats[f], flush=True)
    # W module
    L = [hdr.replace('import MathFormal.Simplicial.CertBits\n', ''.join(f'import MathFormal.Simplicial.{M}D{f}_{j}\n' for f in levelinfo for j in range(len(levelinfo[f][1]))))]
    for f, (dd, parts, thr2) in levelinfo.items():
        nch = 1 << dd
        L.append(f'def WL{f} : List (List (List ℕ)) := [' + ', '.join(f'W{f}_{c}' for c in range(nch)) + ']\n')
        L.append(f'def W{f} (c : ℕ) : List (List ℕ) := WL{f}.getD c []\n')
    L.append(f'end Simplicial.Cert.{M}\n')
    open(f'{OUT}/{M}W.lean', 'w').write('\n'.join(L)); modules.append(f'{M}W')
    # check modules
    lmods = []
    for f, (dd, parts, thr2) in levelinfo.items():
        for j, (lo, hi) in enumerate(parts):
            L = [hdr.replace('import MathFormal.Simplicial.CertBits\n', f'import MathFormal.Simplicial.{M}T\nimport MathFormal.Simplicial.{M}W\nimport Mathlib.Tactic.IntervalCases\n')]
            for c in range(lo, hi):
                L.append(f'theorem lv{f}_{c} : all2 (fun Y ws => extOKM {thr2} T{f} Y ws) (T{f-1}.sub {dd} {c}).toL (W{f} {c}) = true := by\n  decide +kernel\n')
            L.append(f'theorem lvp{f}_{j} : ∀ c, {lo} ≤ c → c < {hi} → all2 (fun Y ws => extOKM {thr2} T{f} Y ws) (T{f-1}.sub {dd} c).toL (W{f} c) = true := by\n  intro c h1 h2\n  interval_cases c\n  exacts [' + ', '.join(f'lv{f}_{c}' for c in range(lo, hi)) + ']\n')
            L.append(f'end Simplicial.Cert.{M}\n')
            open(f'{OUT}/{M}L{f}_{j}.lean', 'w').write('\n'.join(L)); lmods.append(f'{M}L{f}_{j}')
    modules += lmods
    # main module
    imp = ''.join(f'import MathFormal.Simplicial.{m}\n' for m in lmods) + 'import MathFormal.Simplicial.CertCompleteB\n'
    L = [hdr.replace('import MathFormal.Simplicial.CertBits\n', imp)]
    for f in range(1, fmax + 1):
        L.append(f'theorem val{f} : validM {f} T{f} = true := by decide +kernel\n')
    for f, (dd, parts, thr2) in levelinfo.items():
        nch = 1 << dd
        chain = []
        for j, (lo, hi) in enumerate(parts):
            if j < len(parts) - 1:
                chain.append(f'    rcases Nat.lt_or_ge c {hi} with h{j} | h{j}\n    · exact lvp{f}_{j} c (by omega) h{j}\n')
            else:
                chain.append(f'    exact lvp{f}_{j} c (by omega) (by omega)\n')
        L.append(f'theorem level{f} : LevelOKM {thr2} T{f-1} T{f} :=\n  levelOKM_of_sub {dd} W{f} (fun c hc => by\n' + ''.join(chain) + '  )\n')
    bexpr = f'(fun f : ℕ => ({k - 1} : ℤ) * f + {gk(t, k)})' if kind == 'B' else f'(fun f : ℕ => (f : ℤ) + {(t*(t-1))//2 + (k - 1) * t})'
    for f in sorted(targets):
        b = bound_of(kind, k, t, f)
        need = [Z for Z in toL(trees[f]) if e2M(Z) >= 2 * targets[f]]
        dd = 0
        while max(sum(1 for Z in toL(sub(trees[f], dd, c)) if e2M(Z) >= 2 * targets[f]) for c in range(1 << dd)) > CCAP:
            dd += 1
        chunks = []
        for c in range(1 << dd):
            ch = []
            for Z in toL(sub(trees[f], dd, c)):
                if e2M(Z) < 2 * targets[f]: continue
                Zl = [tuple(bits(F)) for F in Z]
                cert, how = make_cert(Zl, t, b)
                assert cert is not None, (name, f, Zl, how)
                ch.append(lcert(cert))
            chunks.append(ch)
        for c, ch in enumerate(chunks):
            L.append(f'def C{f}_{c} : List SCert := [' + ',\n  '.join(ch) + ']\n')
        L.append(f'def C{f} : List (List SCert) := [' + ', '.join(f'C{f}_{c}' for c in range(len(chunks))) + ']\n')
        for c in range(len(chunks)):
            L.append(f'theorem ce{f}_{c} : all2 (fun Z c => validFam {k} (Z.map (bitsTo 32)) && certOK {t} ({bexpr} Z.length) (Z.map (bitsTo 32)) c) ((T{f}.sub {dd} {c}).toL.filter (fun Z => Nat.ble {2*targets[f]} (e2M Z))) (C{f}.getD {c} []) = true := by\n  decide +kernel\n')
        L.append(f'theorem certs{f} : CertsOKM {k} {t} {2*targets[f]} {bexpr} T{f} :=\n  certsOKM_of_sub {dd} C{f} (fun c hc => by\n    interval_cases c\n    exacts [' + ', '.join(f'ce{f}_{c}' for c in range(len(chunks))) + '])\n')
    L.append('def T : ℕ → BM\n' + ''.join(f'  | {f} => T{f}\n' for f in range(1, fmax + 1)) + '  | _ => .em\n')
    L.append('def thr2 : ℕ → ℕ\n' + ''.join(f'  | {f} => {2*thr[f]}\n' for f in range(1, fmax + 1)) + '  | _ => 0\n')
    L.append(f'theorem h1 : (T 1).toL = [[2 ^ {k} - 1]] := by decide +kernel\n')
    L.append(f'theorem hval : ∀ f, 1 ≤ f → f ≤ {fmax} → validM f (T f) = true := by\n  intro f h1 h2\n  interval_cases f\n  exacts [' + ', '.join(f'val{f}' for f in range(1, fmax + 1)) + ']\n')
    L.append(f'theorem hlev : ∀ f, 2 ≤ f → f ≤ {fmax} → LevelOKM (thr2 f) (T (f - 1)) (T f) := by\n  intro f h1 h2\n  interval_cases f\n  exacts [' + ', '.join(f'level{f}' for f in range(2, fmax + 1)) + ']\n')
    L.append(f'theorem hthr : ∀ f, 2 ≤ f → f ≤ {fmax} → thr2 (f - 1) = 0 ∨ thr2 (f - 1) + 2 * (f - 1) ≤ thr2 f := by\n  intro f h1 h2\n  interval_cases f <;> decide\n')
    # final statement
    tl = sorted(targets.items())
    hyp = ' ∨ '.join(f'(#X = {f} ∧ {2 * e} ≤ E2s X)' for f, e in tl)
    rhs = f'({k - 1} : ℝ) * #X + {gk(t, k)}'
    L.append(f'end Simplicial.Cert.{M}\n\nnamespace Simplicial.Cert\n\nopen Finset\n')
    L.append(f'theorem certM_{name} {{V : Type*}} [Fintype V] [LinearOrder V] (X : Finset (Finset V))\n'
             f'    (hX : RC {k} X) (h : {hyp}) (ht : {t} ≤ Fintype.card (Finset V)) :\n'
             f'    ∑ i : Fin {t}, (laplacian_isHermitian X).eigenvalues₀ (Fin.castLE ht i) ≤ {rhs} := by')
    L.append('  rcases h with ' + ' | '.join('⟨hc, he⟩' for _ in tl))
    for f, e in tl:
        L.append(f'  · have := case_boundM {k} {t} {fmax} {M}.T {M}.thr2 {M}.h1 {M}.hval {M}.hlev\n'
                 f'      {M}.hthr {f} {2 * e} (by norm_num) (by norm_num) (by decide) _ {M}.certs{f} X hX hc he ht\n'
                 f'    rw [hc]; push_cast at this ⊢; linarith')
    L.append('\nend Simplicial.Cert\n')
    L.append(f'#print axioms Simplicial.Cert.certM_{name}\n')
    open(f'{OUT}/{M}.lean', 'w').write('\n'.join(L)); modules.append(M)
    json.dump(dict(modules=modules, stats={str(a): b for a, b in stats.items()}, nW=nW),
              open(f'{DATA}/{name}.emitB.json', 'w'))
    print(name, 'modules', len(modules), 'witnesses', nW)

if __name__ == '__main__':
    main(sys.argv[1])
