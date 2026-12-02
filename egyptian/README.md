# What the class equation remembers: unit fractions from finite, compact and discrete groups

Preprint, LaTeX source, Lean 4 formalization, and computation scripts.

Part I studies the class equation of a group, divided by its order, as an Egyptian fraction
1 = Σ 1/|C_G(x)|, and asks what this fraction remembers. Topics: Sylow normality, tame local Galois
groups (where the inverse problem is solved), compact groups (Haar measure of classes, atoms, deficit),
discrete groups (Brown's complete Euler characteristic, virtually free groups), and fusion categories.
Part II is an independent companion on Egyptian fractions with restricted denominators: gap-free floors
for sums of 1/(pq) (Li's conjecture), one as a sum of sphenic reciprocals, and OEIS A255305.

| Path | Contents |
|---|---|
| `preprint.pdf` | Preprint |
| `preprint/` | LaTeX source (main file `preprint.tex`, Part I `sec_*.tex`, Part II `partII*.tex`, bibliographies) |
| `lean/` | Lean 4 + Mathlib formalization (Lake project, library `EgyptianFractions`; all `.lean` files flat in `lean/`) |
| `scripts/` | Computation and certification code (GAP, Python, C, PARI/gp), with its own README mapping claims to scripts |

## Status of the main results

The preprint labels every result as proved, computer-verified, conditional or known. In particular:

- Theorem A (every infinite compact group has positive deficit) is conditional on cited results, among
  them Guralnick–Navarro, which uses the classification of finite simple groups.
- Theorem W (Haar measure of a class in a compact Lie group over a local field) is probably folklore.
- The Part II bound γ_N ≪ p_N^{−1/8} log log p_N, which proves Li's conjecture, relies on a modified form
  of Li's Fourier lemma. It is **proved by hand but not independently verified**; the Lean
  development of Li's proof has not been adapted to it.

## Formalized results

Only exact, finite statements are formalized. Theorems A and W, Brown's formula, the γ_N theorem, and
all numerical computations and certificates are not Lean proofs (see the paper's appendix "What is
formalised in Lean"). All 168 declarations depend only on Lean's standard axioms (`propext`,
`Classical.choice`, `Quot.sound`, or a subset). There is no `sorry`, no `native_decide` and no new
axiom. `lean/Axioms.lean` prints the axioms of every theorem in the library.

File paths are relative to `lean/`.

| Paper statement | Lean name | File |
|---|---|---|
| Class equation as an Egyptian fraction: Σ over classes of 1/\|C_G(x)\| = 1 in ℚ; sums over unions of classes; N_p/\|G\| | `Egyptian.ClassEq.sum_inv_card_centralizer`, `sum_inv_card_centralizer_reps`, `sum_inv_card_centralizer_filter`, `sum_inv_card_centralizer_not_dvd` | `ClassEq.lean` |
| p ∤ \|x^G\| ⇔ x centralizes a Sylow p-subgroup; N_p = \|⋃_S C_G(S)\| | `Egyptian.SylowUnion.not_dvd_classSize_iff`, `Np_eq_card_biUnion` | `SylowUnion.lean` |
| P ⊴ G ⇒ N_p = \|C_G(P)\| divides \|G\| | `Egyptian.SylowUnion.Np_eq_card_centralizer_of_normal`, `Np_dvd_card_of_normal` | `SylowUnion.lean` |
| Lemma F: P ⊴ G Sylow, P ≠ G ⇒ fewer than \|P\| elements have class size divisible by \|G:P\| | `Egyptian.SylowUnion.lemmaF`, `mem_of_index_dvd_classSize` | `SylowUnion.lean` |
| Sylow subgroups of prime order, without Burnside's transfer theorem: P ⊴ G ⇔ N_p ∣ \|G\| ⇔ \|G\| ∣ (p−1)N_p, with the squeeze bounds | `Egyptian.SylowPrime.tfae`, `normal_iff_Np_dvd`, `normal_iff_card_dvd`, `ratio_of_normal`, `ratio_bounds`, `squeeze` | `SylowPrime.lean` |
| Tambara–Yamagami converse: \|G\| = 2m, \|Z(G)\| = 2, all non-central classes of size 2 ⇒ m = 4^r | `Egyptian.TYConverse.ty_converse` (with `commutator_mem_center`, `gauss_sum_sq`) | `TYConverse.lean` |
| Split-extension lemma, finite form: k(V⋊Δ) = k(Δ) + #(Δ-orbits on V∖{1}) for fixed-point-free Δ | `Egyptian.SplitExt.card_conjClasses`, `card_conjClasses'` | `SplitExt.lean` |
| Matrices of the Landau counterexample: A, B of order 3 without eigenvalue 1 over ZMod p (p ≠ 3), (AB)² = [[1,−4],[0,1]] | `Egyptian.SplitExt.orderOf_A_zmod`, `orderOf_B_zmod`, `A_fixed_zmod`, `B_fixed_zmod`, `AB_sq_zmod` | `SplitExt.lean` |
| Crystallographic classes at finite level: conjugation formula in N ⋊ H; N-orbits in the coset of h correspond to coker(1−h); \|range\|·\|ker\| = mⁿ on (ZMod m)ⁿ | `Egyptian.CrystFinite.inl_conj_comm`, `conj_by_N_iff`, `card_coker_eq_card_ker`, `card_range_mul_card_ker_semidirect` | `CrystFinite.lean` |
| Exact identities: Brown's equations for SL₂(ℤ) and PSL₂(ℤ), the p6 wallpaper decomposition, the order-192 class equation | `Egyptian.KroneckerSmall.brown_SL2Z`, `brown_PSL2Z`, `p6_decomposition`, `class_equation_192` | `KroneckerSmall.lean` |
| Sphenic sums: p-adic constraint (no prime divides exactly one term); validity of the Lagrangian lower bound | `Egyptian.SphenicCongruence.lemma1`, `lemma1_numerator`, `no_prime_divides_exactly_one`, `sphenic_lower_bound` | `SphenicCongruence.lean` |
| A255305: telescoping lemma; F(U_k) = O₁(k) + 2g(k−1); a(k) ≤ O₁(k) + 2b(k−1); exact criterion; avoidance lemma; improved sandwich; (H_{k−1}) ⇒ a(k) = O₁ + 2b(k−1) | `Egyptian.ItemsTelescoping.telescoping`, `telescoping_odd_sum`, `frobenius_U`, `upper_bound_O₁`, `criterion`, `avoidance`, `not_mem_distinctSums_of_not_mem_SOne`, `exact_of_H` | `ItemsTelescoping.lean` |

| File | Role |
|---|---|
| `ClassEq.lean`, `SylowUnion.lean`, `SylowPrime.lean` | Class equation; Sylow normality from class sizes |
| `TYConverse.lean` | Fusion categories: the Tambara–Yamagami fraction |
| `SplitExt.lean` | Discrete groups: split extensions and the Landau counterexample |
| `CrystFinite.lean` | Compact groups: profinite completions of crystallographic groups, finite level |
| `KroneckerSmall.lean` | Exact rational identities quoted in the paper |
| `SphenicCongruence.lean`, `ItemsTelescoping.lean` | Part II: sphenic sums and A255305 |

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain (`v4.37.0-rc1`) and Mathlib revision are pinned.

```sh
cd lean
lake exe cache get        # download prebuilt Mathlib
lake build
lake env lean Axioms.lean # print axioms of all theorems
```
