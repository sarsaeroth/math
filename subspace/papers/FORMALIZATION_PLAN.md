# Formalization plan (started 2026-12-01)

**Goal.** Every numbered result in `pearcy-rank-one.tex` and `bishop-atzmon.tex` is proved in Lean 4 /
Mathlib, with no `sorry` and only the standard axioms.

**Exception: published external theorems** that are too large to formalize are stated as explicit
`Prop` hypotheses, with exact references, and are never used as axioms:
* Atzmon, J. Operator Theory 11 (1984);
* [CGMU] Cor. 3.17.

**Location.** All files go in `~/math/lean/MathFormal/Subspace/`.

**Build discipline.** Builds run one at a time (memory rules), each capped at MemoryMax=6G.

## Paper 1: rank-one commutators and Pearcy operators (fully formal)

| WP | Content | Lean file | Status |
|---|---|---|---|
| 1a | Lemma 2.1 (finite rank), telescoping, power-series dichotomy, Prop 4.2 | RankOne.lean | done |
| 1b | Adjoint of a compact operator is compact (Hilbert) | KPS.lean | done |
| 1c | **Kim–Pearcy–Shields theorem** (rank [T,K] ≤ 1 ⇒ hyperinvariant subspace), via `lomonosov_lemma` plus a kernel argument for C = AK and C* | KPS.lean | done |
| 1d | Diagonal operators with respect to a Hilbert basis; matrix entries; [D,K]_ij = (λ_i−λ_j)K_ij; compact K ⇒ K_nn → 0 | Diagonal.lean | done |
| 1e | Proposition 3.1 (structure) and Theorem 4.1 (moment obstruction, full) | Pearcy.lean | done |
| 1f | Corollary 4.4 (circle): discrete measures on 𝕋 with vanishing analytic moments are zero, by the radial-limit argument (no Szegő) | Circle.lean | done |
| 1g | Theorem 5.1 (separated sets): Cauchy transforms analytic off a compact set, identity theorem, compactness of the Cauchy block via norm-limit of truncations (no Hilbert–Schmidt theory) | Separated.lean | done |
| 1h | Theorem 6.1 (contour witness), with Γ a circle separating F₁ (inside) from F₂ (outside) | Contour.lean | done |
| 1i | Theorem 6.3 (rank 3), disc version: functional calculus φ[f], dslope zero-division, Taylor approximation of 1/e on a disc (no Runge) | Rank3.lean, FCalc.lean, Rank3Main.lean, TwoHole.lean, Rank3Dual.lean | done (`rank_commutator_eq_three`) |

**Paper edits to match.**
* Theorems 6.1 and 6.3 are stated for circle-separated sets.
* Corollary 6.2 (decomposable operators, disconnected spectrum) becomes a remark citing standard
  local spectral theory, marked as not formalized.
* The Wolff example (non-vacuity of Theorem 5.1) becomes a remark citing Wolff, marked as not
  formalized.

## Paper 2: Bishop operators

| WP | Content | Lean file | Status |
|---|---|---|---|
| 2a | Beurling-majorant lemma: σ(α) < ∞ plus the [CGMU] bound (hypothesis) ⇒ a Beurling sequence dominates; Theorem 1.1(i) from the Atzmon hypothesis | BishopUpper.lean | done (`bishop_beurling_domination`). Majorant = running max of n·ε(scale n), simpler than the paper's affine infimum. |
| 2b | Bishop operator on L^p, T̃ⁿf = e^{L_n} f∘τⁿ, identity (4.1) | BishopLower.lean | done (`identity_41`, `bwd_unique`) |
| 2c | [CGMU] Lemma 4.2 with the sign statement (proved, not assumed) | BishopWindow.lean, BishopLower.lean | done (`cgmu_lemma42_sign`, `volume_Sexc`) |
| 2d | Theorem 1.1(ii) | BishopLower.lean, BishopDiverge.lean | done (`bishop_atzmon_divergence`) |
| 2e | Lemma 5.1 (no invariant subspace is preserved by multiplication by e^{2πit}; Fejér, L^∞-modules, ergodicity) and Proposition 5.2 | BishopLp.lean, BishopSolid.lean, ZeroDivisor.lean | done (`bishop_mul_invariant_trivial`, `bishop_solid_trivial`, `zero_divisor_hyperinvariant`) |
| 2f | Theorem 4.1 (windowed quasi-analyticity): log-integral theorem via the Cayley transform and Jensen's formula; Gaussian-localized sampling via Poisson summation | Windowed.lean | |

**Paper edit to match.** The Remark at the end of the Bishop paper stays a remark, marked as not
formalized.

## Progress log
* 2026-12-01: Paper 1 WP 1a–1h done. `kim_pearcy_shields` is fully proved, not assumed.
  * Files: KPS.lean, Pearcy.lean, Circle.lean, HSOperator.lean, Separated.lean, Contour.lean.
  * WP 1i (Theorem 6.3) is pending. The plan avoids Runge: use γ(·)(f) ≡ 0 via Liouville gluing, and
    the disc factorization ψ = P·e with Taylor approximation of 1/e.
* 2026-12-01: Paper 2 WP 2a done (BishopUpper.lean). Remaining: 2b–2f. The L^p Bishop-operator
  infrastructure is needed for 2b–2e.
* 2026-12-01: WP 1i done. `rank_commutator_eq_three` is proved with standard axioms only.
  * Rank3.lean: Liouville gluing, the calculus φ[f] (generic Banach space), and Step 1 (u ∉ span{f, Ku}).
  * FCalc.lean: injectivity of the calculus. Uses extract_zeros_poles, Taylor approximation of 1/e, and
    peeling linear factors.
  * Rank3Main.lean: Step 2 (Ku ∉ ℂf), decay at ∞, connectedness of disc exteriors.
  * TwoHole.lean: Fubini on the torus, exterior Cauchy formula, and ∮_{C₁} ab + ∮_{C₂} ab = 0.
  * Rank3Dual.lean: dual steps (via the calculus for precomposition on H*) and the rank-3 linear algebra.
  * The paper's proof says the dual case is "symmetric". In the disc setting this needs the two-hole
    identity, because K is defined by a contour around F₁.
* 2026-12-01: WP 2e done.
  * Lemma 5.1 avoids both Fejér means and L^p duality. Trigonometric polynomials are uniformly dense
    in C(𝕋), which gives continuous multipliers. Clipped continuous L¹-approximants with an a.e.
    subsequence and dominated convergence give bounded measurable multipliers.
  * T-invariance then gives rotation invariance. Truncated quotients show that the support of each
    element of M carries all of L^p. Mathlib's `AddCircle.ergodic_add_right` makes the union of
    rotated supports conull.
  * Prop 5.2 is proved abstractly for two-sided orbits in any Banach space, using Banach–Steinhaus
    for the weak* limit.
* 2026-12-01: I checked the CGMU Lemma 4.2 proof (arXiv:1812.08059v1, §4; HTML version).
  * The proof is elementary. It uses only α = a/q + δ/(qQ) with |δ| < 1, q-periodicity of
    j ↦ {t + ja/q}, and L(x) = Σ_{ℓ<q}(1 + log((x+ℓ)/q)), which has L′ ≥ log q. There is no
    Denjoy–Koksma.
  * Two steps the paper does not display, both checked by hand:
    * the tail bound q(1 + log(q/2ε)) < 2εn/q for n ≥ ε⁻²q² log q;
    * the final inequality (n−q+1)·8ε log q/q − 3εn/q ≥ εn log q/q.
  * Their Theorem 4.1 proof mixes ε = 1/m² with exponents m² vs m⁴, which looks like a typo. This
    is irrelevant here, since we fix ε.
  * The plan for 2b–2d stands. Formalize (4.1) on L^p(𝕋) with backward iterates, then Lemma 4.2 with
    the sign statement, then Theorem 1.1(ii), taking the convergent approximation
    |α − a_k/q_k| < 1/(q_k q_{k+1}) from Mathlib's continued fractions (or as a hypothesis on q).
* 2026-12-01: WP 2b–2d done. `bishop_atzmon_divergence` uses only the standard axioms.
  * The convergent denominators enter through stated properties: q_k ≥ 2, monotone,
    q_{k+2} ≥ 2q_k, gcd(a_k, q_k) = 1, |q_kα − a_k| < 1/q_{k+1}.
  * Backward iterates: `bwd` with `bwdNorm` ∈ [0, ∞]. `bwd_unique` shows any L^p preimage equals it.
  * In the window estimate the formal constant is ε/20, not the paper's ε/8.
* 2026-12-01: Housekeeping done.
  * MathFormal/Subspace/All.lean imports everything, and `lake build MathFormal.Subspace.All` is
    green. Combined axiom check: .work/axioms_all.lean, 17 headline theorems, all standard axioms.
  * Committed on branch `invariant-subspace` (worktree subspace/.work/branch-invariant-subspace),
    commit 032de07, not pushed. It holds subspace/{README.md, papers/, lean/}.
  * The lean/ directory is a standalone lake project, lib MathFormal, root
    MathFormal.Subspace.All, mathlib v4.37.0-rc1.
  * When files change, re-copy ~/math/lean/MathFormal/Subspace/* and the papers into the worktree
    and commit again.

## WP 2f plan (Theorem 4.1, windowed quasi-analyticity)
* C1 Sign split (eq:sign). Split Sᶜ by the sign of L({q t}). The sign is independent of n, and one
  half carries ≥ N/4. Result: ‖T̃^{s n} f‖^p ≥ e^{p c_n} N/4 for n in the window.
  * Reuse cgmu_lemma42_sign: s = sign L({qt}), as in the proof of pointwise_bound.
* C2 Φ(z) = (1/2π)∫_{-a}^{a} φ(θ) e^{-izθ} dθ.
  * Φ is entire; |Φ(z)| ≤ ‖φ‖₁ e^{a|Im z|}/2π; Φ(n) = φ̂(n) up to a unimodular rotation factor.
  * Φ e^{iaz} is bounded on the closed upper half-plane directly, with no Phragmén–Lindelöf.
* C3 Sampling. For h(y) = Φ(y) e^{-s²(y-x)²/2}, cardinal series with aliasing:
    |h(x) − Σ h(n) sinc(x−n)| ≤ (1/π)∫_{|ξ|>π} |ĥ|.
  * Prove it via Mathlib Poisson summation (`Real.tsum_eq_tsum_fourierIntegral_of_rpow_decay`) and
    the Gaussian Fourier transform; ĥ = (φ̃ * Gaussian) by Fubini.
  * A fixed-kernel exact reproduction gives only polynomial tails, which is NOT enough. The kernel
    width must adapt to x (s² = 2(π−a)/|x|).
* C4 Log-integral theorem. If G is bounded and analytic on the upper half-plane, continuous on its
  closure, and G ≢ 0, then ∫ log|G(x)| dx/(1+x²) > −∞.
  * Use a Möbius map sending some z₀ with G(z₀) ≠ 0 to 0, Jensen (Mathlib JensenFormula), then
    Fatou as r→1.
* C5 Assembly: windows → ∫ log⁻|Φ| /(1+x²) = ∞ (reuse BishopDiverge-style summation) → contradiction.
* 2026-12-01: WP 2f progress. C1–C4 are done and compile.
  * C1: BishopLower `sign_split`, via `pointwise_bound_signed` and BishopWindow
    `cgmu_lemma42_sign_explicit`. The sign is that of L({qt}), independent of n.
  * C2: WindowedPhi.lean. Phi is entire, `norm_Phi_le`, `norm_Phi_mul_exp_le`.
  * C3: WindowedSampling `sampling_bound` (abstract, via Poisson + inversion) and WindowedGauss
    `sampling_Phi`:
      ‖Φ x‖ ≤ Σ‖Φ n‖ gk + 2√2 P e^{−π(1/2−b)²/(2s)}
  * C4: LogIntegral `halfplane_log_integral` (Jensen + Fatou + Möbius + change of variables).
  * C5 plan:
    * Theta bound Σ gk_s ≤ θ₀/√s for s ≤ 1, via `Complex.tsum_exp_neg_quadratic`.
    * For x with σx ∈ [2A,B/2]:
        ‖Φ x‖ ≤ C₁(1+√|x|)e^{−η|x|/2},  s = d/|x|, η ≤ πd/8.
    * b(n) = ∫_{[n,n+1]} (L(x)+L(−x))/(1+x²) with L = log⁻‖Φ‖. Apply `divergence_core` with
      ε'' = ε/8 (window [64A, B/64]) to b + log-term.
    * Summability of b comes from C4, which also needs the zero set of Φ on ℝ to be null.
    * Then Φ ≡ 0 ⇒ ψ = 0 a.e., by testing against C_c^∞ via inversion.
    * Translate between coefficients of φ on 𝕋 and Φ(n).
* 2026-12-01: WP 2f done. `windowed_quasianalytic` uses only the standard axioms. New files:
  LogIntegral, WindowedPhi, WindowedSampling, WindowedGauss, WindowedUnique, Windowed.
  * `lake build MathFormal.Subspace.All` is green: 18 headline theorems checked, ~9750 lines, no
    sorry.
  * Every numbered result in both papers is formalized. Exceptions: the Volterra example and the
    remarks marked "not formalized". Atzmon's theorem and [CGMU] Cor. 3.17 enter as hypotheses.
