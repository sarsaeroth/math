# Scripts

Python 3 with `numpy`, `networkx`, `sympy`. Nothing here is needed to build the Lean project; these
scripts generate the certificate data that the Lean kernel checks, and run the numerical checks
reported in the preprint (§ "Numerical and computer-assisted verification").

## `certificates/` — data for the kernel-checked enumerations

| Script | Role |
|---|---|
| `gen.py` | Enumerates ridge-connected families level by level up to isomorphism, restricted to `e ≥ e_min(f)` (the Gram bound settles smaller `e`), and records for every one-facet extension a permutation onto a listed class. Writes `CASE.pkl`. |
| `certs.py` | Ky Fan dual certificates in integers/rationals: a sum of squares plus a diagonally dominant remainder certifying `S_t(L) ≤ bound`. |
| `emit.py`, `emitB.py`, `splitT.py` | Write the Lean data modules (`CertMB*`, packed bitmask format) and the per-module check theorems. |
| `emit_main.py`, `emit_bridge.py` | Write `CertMain.lean` and the case table of `CertBridge.lean`. |
| `params.py` | Windows of `f` and thresholds `e_min(f)` for each case `(k,t)`. |
| `build_seq.sh` | Builds the data modules one at a time (they are memory-heavy; building several in parallel exceeds 6 GB). |

Cases: Conjecture B at `(k,t) = (3,4), (4,6), (4,7), (5,7), (5,8), (6,8), (6,9), (7,10)` and
Lew's inequality at `t = 2` for `k = 3, f ≤ 5` and `k = 4, f ≤ 7`. The Lean side
(`CertDefs`, `CertBits`, `CertComplete*`, `CertSpectral`) proves once and for all that a
certificate implies the bound for the real Laplacian, and that the extension witnesses imply
completeness of the list; no canonical form is trusted.

Generated modules import `MathFormal.Simplicial.<Module>`; in `lean/` these prefixes are removed
(flat layout). Data files (`*.pkl`, about 80 MB) are not included; `gen.py CASE` regenerates them.
Set `CERT_DATA` to choose where they are written.

## `checks/` — numerical checks (not part of any proof)

| Script | Check |
|---|---|
| `simp.py`, `simp_t.py` | Exhaustive over all 2²⁰ pure 2-complexes on 6 vertices: max of `S_t − 2f` equals `g_3(t)` |
| `lew_exh.py` | Same family: Lew's conjecture, with the maxima equal to `ℓ_6(u)` |
| `shifted.py`, `summary.py`, `dr_check.py`, `kk_check.py` | Shifted families: Duval–Reiner spectrum, `max Φ = g_k(t)`, `g_k = t + KK_k` |
| `check_h.py`, `check_split.py`, `exact_range.py` | Gram bound, degree-split bound (Theorem 8.1), Abebe's inequality, range of the Gram method |
| `shift_test.py` | Combinatorial shifting can decrease `S_t` (Remark 11.2) |
| `degplus.py` | `S_t(L) ≤ S_t(D) + (k−1)t` fails (complement of the 7-cycle) |
| `lew_f5.py`, `enum_gen.py`, `enum_dense2.py`, `gram_window2.py`, `common.py` | Python versions of the small-case enumerations |
| `dual_test.py`, `approxB_test.py`, `orient_test.py`, `blowup_test.py` | Complement duality, approximate Conjecture B, oriented pseudomanifolds, Paley blow-ups |
| `cascade.py` | The cascade function `g_k` |
