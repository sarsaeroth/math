# Invariant subspaces: rank-one commutators, Pearcy operators, Bishop operators

Two papers and their Lean 4 + Mathlib formalization.

| Path | Contents |
|---|---|
| `papers/pearcy-rank-one.{tex,pdf}` | Rank-one commutators and rank-one perturbations of diagonal operators |
| `papers/bishop-atzmon.{tex,pdf}` | The exact threshold of the Atzmon method for Bishop operators |
| `papers/FORMALIZATION_PLAN.md` | Work packages and progress log of the formalization |
| `lean/` | Lake project, library `MathFormal`, root `MathFormal.Subspace.All` (Mathlib `v4.37.0-rc1`) |

Every listed theorem is proved without `sorry` and depends only on `propext`, `Classical.choice`, `Quot.sound`.

## Rank-one paper: fully formalized

| Result | Lean theorem |
|---|---|
| Lomonosov (hyperinvariant form) | `lomonosov_hyperinvariant` (Schauder via vendored Brouwer, `XmumBrouwer/`, MIT) |
| Kim–Pearcy–Shields theorem | `kim_pearcy_shields` |
| Lemma 2.1 | `RankOne.exists_invariant_of_finiteRank_commutator` |
| Proposition 3.1 | `Pearcy.pearcy_structure`, `Pearcy.pearcy_converse` |
| Theorem 4.1 / Prop. 4.2 | `Pearcy.pearcy_moment_obstruction` / `RankOne.moment_dichotomy` |
| Corollary 4.4 | `Pearcy.no_witness_on_circle` |
| Theorem 5.1 | `Pearcy.separated_witness`, `Pearcy.separated_hyperinvariant` |
| Theorem 6.1 (circle version) | `Pearcy.contour_witness_explicit` |
| Theorem 6.3 (disc version) | `Pearcy.rank_commutator_eq_three` |

The following are not formalized: Example 4.5 (Volterra) and the two remarks marked "not formalized". One of those remarks is the general-cycle form of Theorem 6.1, which gives Corollary 6.2.

## Bishop paper

| Result | Lean theorem |
|---|---|
| Theorem 1.1(i), reduction to Atzmon | `Bishop.bishop_beurling_domination` (assumes [CGMU] Cor. 3.17; Atzmon's theorem is external) |
| Theorem 1.1(ii) | `Bishop.bishop_atzmon_divergence` |
| [CGMU] Lemma 4.2 with sign; \|S\| ≤ 20ε; identity (4.1) | `Bishop.cgmu_lemma42_sign`, `Bishop.volume_Sexc`, `Bishop.identity_41`, `Bishop.bwd_unique` |
| Lemma 5.1 | `Bishop.bishop_mul_invariant_trivial`, `Bishop.bishop_solid_trivial` |
| Proposition 5.2 | `zero_divisor_hyperinvariant` |
| Theorem 4.1 (windowed quasi-analyticity) | `Windowed.windowed_quasianalytic` (via `Bishop.sign_split`, `Windowed.sampling_Phi`, `LogInt.halfplane_log_integral`, `Windowed.psi_ae_zero`) |

Every numbered result in both papers is formalized. The only exceptions are the Volterra example and the remarks marked "not formalized". The two published external theorems, Atzmon's theorem and [CGMU] Cor. 3.17, enter Theorem 1.1(i) as explicit hypotheses.

The convergent denominators enter Theorem 1.1 only through the properties the proofs use:
- q_k ≥ 2, monotone;
- q_{k+2} ≥ 2q_k;
- gcd(a_k, q_k) = 1;
- |q_k α − a_k| < 1/q_{k+1}.
