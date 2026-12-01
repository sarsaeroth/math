# Distribution properties of conference matrices and the quadratic sign discrepancy

Preprint, LaTeX source, and Lean 4 formalization.

| Path | Contents |
|---|---|
| `preprint.pdf` | Preprint |
| `preprint/` | LaTeX source (main file, section files, bibliography) |
| `lean/` | Lean 4 + Mathlib formalization (Lake project, library `QuadraticDiscrepancy`; all `.lean` files flat in `lean/`) |
| `scripts/` | Certification and computation code (interval arithmetic, exhaustive searches) |

## Formalized results

Only exact, finite statements are formalized. The probabilistic and asymptotic estimates, the cap, the quadrature
and the interval-arithmetic certificates are not Lean proofs (see the paper's appendix "What is formalised in Lean").
All results below depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`; `QuadStep1SE.theta_collapse` uses only `propext`). There is no
`sorry`, no `native_decide` and no new axiom. `lean/Axioms.lean` prints the axioms of every theorem in the library.

File paths are relative to `lean/`.

| Paper statement | Lean name | File |
|---|---|---|
| Cube bound (`max` of `|Q_A|` over `[-1,1]^n` equals `M(A)` for zero diagonal) | `QuadSec1.cube_bound` | `Sec1Bounds.lean` |
| Polarisation lemma (`|xᵀAy| ≤ 4M` on the cube) | `QuadSec1.polarization`, `QuadSec1.bilinear_bound` | `Sec1Bounds.lean` |
| Real eigenpairs: `|λ|³ ≤ 2dM` | `QuadSec1.eig_cube` | `Sec1Bounds.lean` |
| Gaussian / threshold rounding algebra | `QuadSec1.gauss_diag`, `gauss_diff`, `arcsin_sub_ge`, `rounding_cross` | `Sec1Bounds.lean` |
| Spectral norm and discrepancy theorem: `(uᵀAv)² ≤ 8M(A)` for unit `u, v` (via Hadamard three lines) | `QuadSec1.bilin_sq_le_M` (with `complex_bilin_le`, `bilin_sq_le`, `bilin_sq_le_general`, `cubeBound_of_M`) | `Sec1Spectral.lean` |
| Sharpness remark: `tr A⁴ ≤ 4n(n−1)M` | `QuadSec1.trace_fourth_le_M` (with `trace_fourth_le`, `trace_pow_four`) | `Sec1Spectral.lean` |
| Own-flip identity `Q(e+o) − Q(e−o) = 2oᵀAe`; two-sign expansion and its odd part | `QuadStep2.flip_split`, `flip_decomp`, `flip_odd` | `Step2Fresh.lean` |
| Rademacher interpolation; evenness in the swap identity; two-path and link-weight identities | `QuadStep2.rademacher_ibp`, `sign_sum_neg`, `two_path_matrix`, `link_weight` | `Step2Fresh.lean` |
| Two-label weights, swap decomposition, second-order label coefficients, cross-influence bound | `QuadStep3.label_weight`, `label_weight_neg`, `swap_decomp`, `label_sq`, `label_sq_real`, `label_mixed`, `cross_avg`, `cross_influence` | `Step3Seed.lean` |
| State-evolution value of the divergence-free scheme (comparison with AMP) | `QuadStep1SE.theta_collapse`, `divfree_value` | `Step1SE.lean` |
| Monotonicity of `M_n` under principal submatrices (averaging out one coordinate) | `Quadratic.Sec2.interp_one`, `interp_abs` | `Sec2SDP.lean` |
| Lift decomposition identity; block algebra of lifts and doublings | `Quadratic.Existence.lift_decomp`, `block_split`, `bil_transpose`, `double_swap` | `ExistenceLift.lean` |
| Scalar facts behind the `R_cut` lemma on `G` (parts (i)–(iii)) | `Quadratic.Rcut.g_ge`, `g_le`, `g_sq_le`, `offdiag_le_half`, `pos_part_sq_add_le`, `row_cubic_le`, `abs_sub_sin_le`, `margin_row` | `Rcut.lean` |
| No linear-lift certificate below 1/2 (the threshold rearrangement) | `Quadratic.Rcut.lift_threshold` | `Rcut.lean` |
| Degree-2 certificate: `xᵀWx = n − 2‖P₋x‖²` for symmetric orthogonal `W`; `tr C⁴ = nd²` | `QuadSec4.conf_uncertainty_minus`, `conf_uncertainty_plus`, `conf_trace_four` | `Sec4Conference.lean` |
| Parity lemma: `Q ≡ C(n,2) (mod 2)`; `Q` odd for `n ≡ 2 (mod 4)` | `Quadratic.Conference.halfForm_modEq`, `halfForm_odd` | `ConfParity.lean` |
| Deficit as a regularity defect (deficit identity, `Σ s_v² = nd`, projection form) | `Quadratic.Conference.deficit_identity`, `sum_field_sq`, `deficit_eq_projection` | `ConfWeighing.lean` |
| Integrality bound (Momihara–Suda) and its equality case | `Quadratic.Conference.conf_form_bound`, `odd_sq_bound_eq_iff` | `ConfParity.lean`, `ConfWeighing.lean` |
| Non-attainment for `d = 4k²+1`, by parity and by the equitable partition | `Quadratic.Conference.halfForm_le_of_four_sq_add_one`, `no_symeq_four_sq_add_one` | `ConfParity.lean`, `ConfQuotient.lean` |
| Symmetric equality proposition | `Quadratic.Conference.symeq_iff`, `symeq_count`, `symeq_parity`, `symeq_quotient_sq` | `ConfQuotient.lean` |
| Quotients of conference matrices | `Quadratic.Conference.quot_int`, `quot_sq`, `quot_K_symm`, `quot_deficit`, `quot_field` | `ConfQuotient.lean` |
| Two-orbit corollary (the 2×2 arithmetic and the diagonal-commutant step) | `Quadratic.Conference.two_orbit`, `two_orbit_value_abs`, `diag_comm_const` | `ConfQuotient.lean` |
| Wang's fully frustrated cube: `A_n² = nI`, Clifford relations | `Quadratic.Conference.Cube.Acube_sq`, `Γ_sq`, `Γ_anticomm`, `Γ_transpose`, `Γ_par_anticomm` | `ConfCube.lean` |
| Frustration-index bound; spectral bound attained only at powers of four | `Quadratic.Conference.Cube.Fcube_bound`, `pow_four_of_spectral_attained` | `ConfCube.lean` |
| Pair-refinement identities; `F₄ = 8` (kernel `decide`) | `Quadratic.Conference.Cube.pair_refinement`, `F4` | `ConfRefinement.lean`, `ConfSmall.lean` |
| Paley matrices at square orders, explicit instances: Paley conference matrix on `F_{q²} ∪ {∞}` with a Boolean `√(q²)`-eigenvector, `q = 3, 5, 7` (kernel `decide`) | `Quadratic.Sec56.C3_conf`, `C3_eig`, `C3_value`, `C5_conf`, `C5_eig`, `C7_eig`, `C7_value` | `Sec56Paley.lean` |

| File | Role |
|---|---|
| `Sec1Bounds.lean`, `Sec1Spectral.lean` | Preliminaries: cube bound, polarisation, spectral bound |
| `Step1SE.lean`, `Step2Fresh.lean`, `Step3Seed.lean` | Exact identities behind the two-seed and `k`-seed rounding schemes |
| `Rcut.lean`, `ExistenceLift.lean`, `Sec2SDP.lean` | Linear lifts, the cut relaxation, monotonicity of `M_n` |
| `Sec4Conference.lean`, `Sec56Paley.lean` | Conference-matrix identities; explicit Paley instances |
| `ConfWeighing.lean` | Common core for symmetric `W` with `W² = wI` (conference matrices and Wang's cube) |
| `ConfParity.lean`, `ConfQuotient.lean` | Parity, integrality bound, symmetric equality, quotients, two orbits |
| `ConfCube.lean`, `ConfRefinement.lean`, `ConfSmall.lean` | Wang's fully frustrated hypercube |

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain (`v4.37.0-rc1`) and Mathlib revision are pinned.

```sh
cd lean
lake exe cache get        # download prebuilt Mathlib
lake build
lake env lean Axioms.lean # print axioms of all theorems
```
