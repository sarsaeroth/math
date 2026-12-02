import MathFormal.Subspace.KPS
import MathFormal.Subspace.RankOne

/-!
# Rank-one-commutator witnesses for diagonal-plus-rank-one operators

Setting: `H` a Hilbert space with a Hilbert basis `b : HilbertBasis ℕ ℂ H`, a diagonal operator
`D` with `D (b i) = λ i • b i` (`λ` injective), vectors `u, v` with all coordinates nonzero, and
`T = D + u ⊗ v`, i.e. `T z = D z + ⟪v, z⟫ u`.

* `pearcy_structure` (Proposition 3.1): a compact `K ≠ 0` with `[D, K] = x ⊗ y` and
  `[T, K] = f ⊗ g`, where `T` and `T*` have no eigenvalues, satisfies `x ≠ 0`, `y ≠ 0`, disjoint
  infinite supports, zero diagonal, and `K u = α x`, `⟪v, K w⟫ = c ⟪y, w⟫` with `α c = 0`.
* `pearcy_converse` (converse of Proposition 3.1).
* `pearcy_moment_obstruction` (Theorem 4.1): under the same hypotheses, `u` is not cyclic for `T`
  or `v` is not cyclic for `T*`.
-/

open Filter Topology Module End ContinuousLinearMap
open scoped InnerProduct

namespace MathFormal.Subspace.Pearcy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "⟪" a ", " b "⟫" => @inner ℂ _ _ a b

/-- `u` is a cyclic vector of `T`: nothing nonzero is orthogonal to all `T^m u`. -/
def IsCyclicVec (T : H →L[ℂ] H) (u : H) : Prop :=
  ∀ z : H, (∀ m : ℕ, ⟪z, (T ^ m) u⟫ = 0) → z = 0

/-- `T` has no eigenvalues. -/
def NoEigen (T : H →L[ℂ] H) : Prop := ∀ (μ : ℂ) (z : H), T z = μ • z → z = 0

section Basis

variable (b : HilbertBasis ℕ ℂ H)

/-- Vectors with equal coordinates are equal. -/
theorem b_ext {w w' : H} (h : ∀ j, ⟪b j, w⟫ = ⟪b j, w'⟫) : w = w' := by
  apply b.repr.injective
  ext j
  rw [b.repr_apply_apply, b.repr_apply_apply, h j]

theorem b_inner (i j : ℕ) : ⟪b i, b j⟫ = if i = j then 1 else 0 := by
  classical
  exact orthonormal_iff_ite.mp b.orthonormal i j

/-- Expansion of `⟪z, w⟫` in coordinates. -/
theorem hasSum_coord (z w : H) : HasSum (fun j => ⟪z, b j⟫ * ⟪b j, w⟫) ⟪z, w⟫ :=
  b.hasSum_inner_mul_inner z w

/-- Expansion of `w`. -/
theorem hasSum_vec (w : H) : HasSum (fun j => ⟪b j, w⟫ • b j) w := by
  simpa [b.repr_apply_apply] using b.hasSum_repr w

/-- A vector whose coordinates vanish off a finite set lies in the span of those basis vectors. -/
theorem mem_span_of_coord_zero (s : Finset ℕ) (w : H) (h : ∀ j, j ∉ s → ⟪b j, w⟫ = 0) :
    w ∈ Submodule.span ℂ (b '' (s : Set ℕ)) := by
  have hs := hasSum_vec b w
  have hfin : HasSum (fun j => ⟪b j, w⟫ • b j) (∑ j ∈ s, ⟪b j, w⟫ • b j) :=
    hasSum_sum_of_ne_finset_zero (fun j hj => by rw [h j hj, zero_smul])
  rw [hs.unique hfin]
  exact Submodule.sum_mem _ fun j hj =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

end Basis

section Diagonal

variable (b : HilbertBasis ℕ ℂ H) (lam : ℕ → ℂ) (D : H →L[ℂ] H)
  (hD : ∀ i, D (b i) = lam i • b i)
include hD

theorem adjoint_D_basis (i : ℕ) : (D†) (b i) = (starRingEnd ℂ) (lam i) • b i := by
  apply b_ext b
  intro j
  rw [adjoint_inner_right, hD, inner_smul_left, inner_smul_right, b_inner]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij]

theorem inner_D (i : ℕ) (z : H) : ⟪b i, D z⟫ = lam i * ⟪b i, z⟫ := by
  rw [← adjoint_inner_left, adjoint_D_basis b lam D hD, inner_smul_left]
  simp

end Diagonal

/-- Hilbert-space form of the finite-rank lemma: a finite-rank `K ≠ 0` with a rank-one commutator
forces an eigenvalue of `T` or of `T*`. -/
theorem eigen_of_finiteRank (T K : H →L[ℂ] H) (hK0 : K ≠ 0)
    (hfin : FiniteDimensional ℂ (LinearMap.range (K : H →ₗ[ℂ] H)))
    (f g : H) (hcomm : ∀ w, T (K w) - K (T w) = ⟪g, w⟫ • f) :
    ¬ NoEigen T ∨ ¬ NoEigen (T†) := by
  set R := LinearMap.range (K : H →ₗ[ℂ] H)
  have eigen_in : ∀ (S : H →L[ℂ] H) (E : Submodule ℂ H), FiniteDimensional ℂ E → E ≠ ⊥ →
      (∀ z ∈ E, S z ∈ E) → ¬ NoEigen S := by
    intro S E hE hne hSE hno
    haveI := hE
    haveI : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hne
    have hSE' : ∀ z ∈ E, (S : End ℂ H) z ∈ E := hSE
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((S : End ℂ H).restrict hSE')
    obtain ⟨z, hz, hz0⟩ := hμ.exists_hasEigenvector
    have hSz : S z = μ • (z : H) := by
      have := congrArg Subtype.val (mem_eigenspace_iff.mp hz)
      simpa using this
    exact hz0 (Subtype.ext (hno μ z hSz))
  have hRne : R ≠ ⊥ := by
    intro h; apply hK0; ext w
    have : K w ∈ R := LinearMap.mem_range_self _ w
    rw [h, Submodule.mem_bot] at this; simpa using this
  by_cases hf : f ∈ R
  · left
    apply eigen_in T R hfin hRne
    rintro _ ⟨w, rfl⟩
    have h1 : T (K w) = K (T w) + ⟪g, w⟫ • f := by rw [← hcomm w]; abel
    change T (K w) ∈ R
    rw [h1]
    exact R.add_mem (LinearMap.mem_range_self _ _) (R.smul_mem _ hf)
  · right
    set N := LinearMap.ker (K : H →ₗ[ℂ] H)
    have hTN : ∀ w ∈ N, T w ∈ N := by
      intro w hw
      have hw' : K w = 0 := LinearMap.mem_ker.mp hw
      have h1 : K (T w) = -(⟪g, w⟫ • f) := by
        have := hcomm w; rw [hw', map_zero, zero_sub] at this; rw [← this, neg_neg]
      by_cases hg : ⟪g, w⟫ = 0
      · show K (T w) = 0; rw [h1, hg, zero_smul, neg_zero]
      · exfalso; apply hf
        have : f = -(⟪g, w⟫)⁻¹ • K (T w) := by
          rw [h1, neg_smul, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hg, one_smul]
        rw [this]; exact R.smul_mem _ (LinearMap.mem_range_self _ _)
    -- `Nᗮ` is `T†`-invariant, finite-dimensional and nonzero
    have hNc : IsClosed (N : Set H) := K.isClosed_ker
    haveI : CompleteSpace N := hNc.completeSpace_coe
    apply eigen_in (T†) Nᗮ
    · -- `K` restricted to `Nᗮ` is injective into the finite-dimensional range
      have hinj : Function.Injective (fun z : Nᗮ => (⟨K z, LinearMap.mem_range_self _ _⟩ : R)) := by
        intro z1 z2 h
        have h' : K ((z1 : H) - z2) = 0 := by
          rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val h)
        have hmem : (z1 : H) - z2 ∈ N := h'
        have hmem' : (z1 : H) - z2 ∈ Nᗮ := Nᗮ.sub_mem z1.2 z2.2
        have := Submodule.inf_orthogonal_eq_bot N
        have h0 : (z1 : H) - z2 = 0 := by
          have : (z1 : H) - z2 ∈ N ⊓ Nᗮ := ⟨hmem, hmem'⟩
          rw [Submodule.inf_orthogonal_eq_bot] at this
          simpa using this
        exact Subtype.ext (sub_eq_zero.mp h0)
      let L : Nᗮ →ₗ[ℂ] R :=
        { toFun := fun z => ⟨K z, LinearMap.mem_range_self _ _⟩
          map_add' := fun a c => Subtype.ext (by simp)
          map_smul' := fun a c => Subtype.ext (by simp) }
      exact Module.Finite.of_injective L hinj
    · intro h
      apply hK0
      have htop : N = ⊤ := by
        rw [← Submodule.orthogonal_orthogonal N, h, Submodule.bot_orthogonal_eq_top]
      ext w
      have : w ∈ N := htop ▸ Submodule.mem_top
      exact LinearMap.mem_ker.mp this
    · intro z hz w hw
      rw [← adjoint_inner_left, adjoint_adjoint]
      exact hz _ (hTN w hw)

section Main


/-- The entries of `[D, K] = x ⊗ y`. -/
theorem entry_formula (b : HilbertBasis ℕ ℂ H) (lam : ℕ → ℂ) (D : H →L[ℂ] H) (hD : ∀ i, D (b i) = lam i • b i) (K : H →L[ℂ] H) (x y : H) (hDK : ∀ w, D (K w) - K (D w) = ⟪y, w⟫ • x)
    (i j : ℕ) : (lam i - lam j) * ⟪b i, K (b j)⟫ = ⟪b i, x⟫ * ⟪y, b j⟫ := by
  have h := congrArg (fun z => ⟪b i, z⟫) (hDK (b j))
  simp only [inner_sub_right, inner_smul_right, hD, map_smul] at h
  rw [inner_D b lam D hD] at h
  rw [sub_mul, h, mul_comm]

/-- Off-diagonal entries vanish in a row where `x` vanishes. -/
theorem row_zero (b : HilbertBasis ℕ ℂ H) (lam : ℕ → ℂ) (hlam : Function.Injective lam) (D : H →L[ℂ] H) (hD : ∀ i, D (b i) = lam i • b i) (K : H →L[ℂ] H) (x y : H) (hDK : ∀ w, D (K w) - K (D w) = ⟪y, w⟫ • x)
    (i : ℕ) (hi : ⟪b i, x⟫ = 0) (w : H) :
    ⟪b i, K w⟫ = ⟪b i, K (b i)⟫ * ⟪b i, w⟫ := by
  have hadj : (K†) (b i) = (starRingEnd ℂ) ⟪b i, K (b i)⟫ • b i := by
    apply b_ext b; intro j
    rw [adjoint_inner_right, inner_smul_right, b_inner]
    by_cases hji : j = i
    · subst hji; simp [inner_conj_symm]
    · have hent := entry_formula b lam D hD K x y hDK i j
      rw [hi, zero_mul] at hent
      have hne : lam i - lam j ≠ 0 := sub_ne_zero.mpr (fun h => hji (hlam h).symm)
      have h0 : ⟪b i, K (b j)⟫ = 0 := (mul_eq_zero.mp hent).resolve_left hne
      simp only [hji, if_false, mul_zero]
      rw [← inner_conj_symm, h0, map_zero]
  rw [← adjoint_inner_left, hadj, inner_smul_left]
  simp

/-- A column where `y` vanishes is a multiple of the basis vector. -/
theorem col_zero (b : HilbertBasis ℕ ℂ H) (lam : ℕ → ℂ) (hlam : Function.Injective lam) (D : H →L[ℂ] H) (hD : ∀ i, D (b i) = lam i • b i) (K : H →L[ℂ] H) (x y : H) (hDK : ∀ w, D (K w) - K (D w) = ⟪y, w⟫ • x)
    (j : ℕ) (hj : ⟪y, b j⟫ = 0) : K (b j) = ⟪b j, K (b j)⟫ • b j := by
  apply b_ext b; intro i
  rw [inner_smul_right, b_inner]
  by_cases hij : i = j
  · subst hij; simp
  · have hent := entry_formula b lam D hD K x y hDK i j
    rw [hj, mul_zero] at hent
    have hne : lam i - lam j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hlam h))
    simp only [hij, if_false, mul_zero]
    exact (mul_eq_zero.mp hent).resolve_left hne

/-- Diagonal entries of a compact operator tend to zero. -/
theorem diag_tendsto_zero (b : HilbertBasis ℕ ℂ H) (K : H →L[ℂ] H) (hK : IsCompactOperator K) :
    Tendsto (fun n => ⟪b n, K (b n)⟫) atTop (𝓝 0) := by
  -- first `K (b n) → 0`
  have hKb : Tendsto (fun n => K (b n)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    by_contra hcon
    rw [Metric.tendsto_atTop] at hcon
    push Not at hcon
    obtain ⟨ε, hε, hfreq⟩ := hcon
    -- infinitely many `n` with `‖K (b n)‖ ≥ ε`
    have hinf : ∀ N, ∃ n ≥ N, ε ≤ ‖K (b n)‖ := by
      intro N; obtain ⟨n, hn, h⟩ := hfreq N
      exact ⟨n, hn, by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using h⟩
    choose φ0 hφ0 hφε using hinf
    -- a strictly increasing subsequence
    let ψ : ℕ → ℕ := fun k => Nat.rec (φ0 0) (fun _ m => φ0 (m + 1)) k
    have hψmono : StrictMono ψ := strictMono_nat_of_lt_succ fun k =>
      Nat.lt_of_succ_le (hφ0 (ψ k + 1))
    have hψε : ∀ k, ε ≤ ‖K (b (ψ k))‖ := by
      intro k; cases k with
      | zero => exact hφε 0
      | succ k => exact hφε (ψ k + 1)
    -- compactness: a convergent further subsequence
    obtain ⟨Kc, hKc, hpre⟩ := hK
    have hball : ∃ r > 0, Metric.closedBall (0 : H) r ⊆ K ⁻¹' Kc := by
      obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hpre
      exact ⟨r / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hrV⟩
    obtain ⟨r, hr, hrV⟩ := hball
    have hmem : ∀ k, K ((r : ℂ) • b (ψ k)) ∈ Kc := by
      intro k; apply hrV
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, b.orthonormal.1]
      simp [abs_of_pos hr]
    obtain ⟨z, -, χ, hχ, hlim⟩ := hKc.tendsto_subseq hmem
    -- `⟪z, K (r b_n)⟫ → 0` by Bessel, but tends to `‖z‖²`
    have hbessel' : Tendsto (fun n => ⟪b n, (K†) z⟫) atTop (𝓝 0) := by
      have hs := b.orthonormal.inner_products_summable ((K†) z)
      have h1 := hs.tendsto_atTop_zero
      have h2 := h1.sqrt
      simp only [Real.sqrt_zero] at h2
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine h2.congr fun n => ?_
      rw [Real.sqrt_sq (norm_nonneg _)]
    have hbessel : Tendsto (fun n => ⟪(K†) z, b n⟫) atTop (𝓝 0) := by
      have := (Complex.continuous_conj.tendsto 0).comp hbessel'
      simp only [map_zero] at this
      refine this.congr fun n => ?_
      simp [Function.comp, inner_conj_symm]
    have hsub : Tendsto (fun k => ⟪z, K ((r : ℂ) • b (ψ (χ k)))⟫) atTop (𝓝 0) := by
      have := (hbessel.comp (hψmono.comp hχ).tendsto_atTop).const_mul (r : ℂ)
      simp only [mul_zero] at this
      refine this.congr fun k => ?_
      simp [map_smul, inner_smul_right, ← adjoint_inner_right, Function.comp]
    have hto : Tendsto (fun k => ⟪z, K ((r : ℂ) • b (ψ (χ k)))⟫) atTop (𝓝 ⟪z, z⟫) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp hlim
    have hz0 : ⟪z, z⟫ = 0 := tendsto_nhds_unique hto hsub
    have hz : z = 0 := inner_self_eq_zero.mp hz0
    -- but `‖K (r b_n)‖ ≥ r ε` along the subsequence
    have hnorm : Tendsto (fun k => ‖K ((r : ℂ) • b (ψ (χ k)))‖) atTop (𝓝 0) := by
      have := (continuous_norm.tendsto z).comp hlim
      rw [hz, norm_zero] at this
      exact this
    have hlow : ∀ k, r * ε ≤ ‖K ((r : ℂ) • b (ψ (χ k)))‖ := by
      intro k
      rw [map_smul, norm_smul]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left (hψε _) hr.le
    have := ge_of_tendsto' hnorm hlow
    have : 0 < r * ε := mul_pos hr hε
    linarith
  -- then the diagonal entries
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    ((continuous_norm.tendsto 0).comp hKb |>.trans (by simp))
  calc ‖⟪b n, K (b n)⟫‖ ≤ ‖b n‖ * ‖K (b n)‖ := norm_inner_le_norm _ _
    _ = ‖K (b n)‖ := by rw [b.orthonormal.1, one_mul]

/-- A vector outside a finite-dimensional subspace has a nonzero inner product with some vector
orthogonal to the subspace. -/
theorem exists_orth_inner_ne (W : Submodule ℂ H) [FiniteDimensional ℂ W] (p : H) (hp : p ∉ W) :
    ∃ w ∈ Wᗮ, ⟪p, w⟫ ≠ 0 := by
  refine ⟨p - W.starProjection p, W.sub_starProjection_mem_orthogonal p, ?_⟩
  intro h
  have h1 : ⟪W.starProjection p, p - W.starProjection p⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (W.starProjection_apply_mem p)
      (W.sub_starProjection_mem_orthogonal p)
  have h2 : ⟪p - W.starProjection p, p - W.starProjection p⟫ = 0 := by
    rw [inner_sub_left, h, h1, sub_zero]
  apply hp
  have := inner_self_eq_zero.mp h2
  rw [sub_eq_zero] at this
  rw [this]; exact W.starProjection_apply_mem p

/-- Dual vector for an independent pair: `⟪y, w⟫ = 1`, `⟪v, w⟫ = 0`. -/
theorem exists_dual (y v : H) (hyv : y ∉ Submodule.span ℂ {v}) :
    ∃ w, ⟪y, w⟫ = 1 ∧ ⟪v, w⟫ = 0 := by
  obtain ⟨w, hw, hyw⟩ := exists_orth_inner_ne (Submodule.span ℂ {v}) y hyv
  have hvw : ⟪v, w⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hw v (Submodule.mem_span_singleton_self v)
  refine ⟨(⟪y, w⟫)⁻¹ • w, ?_, ?_⟩
  · rw [inner_smul_right, inv_mul_cancel₀ hyw]
  · rw [inner_smul_right, hvw, mul_zero]

/-- **Proposition 3.1** (structure of witnesses with `rank [D, K] ≤ 1`). -/
theorem pearcy_structure (b : HilbertBasis ℕ ℂ H) (lam : ℕ → ℂ) (hlam : Function.Injective lam)
    (D : H →L[ℂ] H) (hD : ∀ i, D (b i) = lam i • b i)
    (u v : H) (hu : ∀ i, ⟪b i, u⟫ ≠ 0) (hv : ∀ i, ⟪v, b i⟫ ≠ 0)
    (T : H →L[ℂ] H) (hT : ∀ z, T z = D z + ⟪v, z⟫ • u) (hTn : NoEigen T) (hTsn : NoEigen (T†))
    (K : H →L[ℂ] H) (hK : IsCompactOperator K) (hK0 : K ≠ 0) (x y : H)
    (hDK : ∀ w, D (K w) - K (D w) = ⟪y, w⟫ • x) (f g : H)
    (hcomm : ∀ w, T (K w) - K (T w) = ⟪g, w⟫ • f) :
    x ≠ 0 ∧ y ≠ 0 ∧ (∀ i, ⟪b i, x⟫ * ⟪y, b i⟫ = 0) ∧ (∀ i, ⟪b i, K (b i)⟫ = 0) ∧
      {i | ⟪b i, x⟫ ≠ 0}.Infinite ∧ {j | ⟪y, b j⟫ ≠ 0}.Infinite ∧
      ∃ α c : ℂ, α * c = 0 ∧ K u = α • x ∧ ∀ w, ⟪v, K w⟫ = c * ⟪y, w⟫ := by
  set d : ℕ → ℂ := fun n => ⟪b n, K (b n)⟫ with hd
  have hdt : Tendsto d atTop (𝓝 0) := diag_tendsto_zero b K hK
  have hent := entry_formula b lam D hD K x y hDK
  have hdiag : ∀ i, ⟪b i, x⟫ * ⟪y, b i⟫ = 0 := by
    intro i; have := hent i i; rw [sub_self, zero_mul] at this; exact this.symm
  have hu0 : u ≠ 0 := by
    intro h; apply hu 0; rw [h, inner_zero_right]
  -- the commutator in terms of `p = K† v`, `q = K u`
  set p := (K†) v with hp
  set q := K u with hq
  have hN : ∀ w, ⟪g, w⟫ • f = ⟪y, w⟫ • x + ⟪p, w⟫ • u - ⟪v, w⟫ • q := by
    intro w
    rw [← hcomm w, hT, hT, ← hDK w, map_add, map_smul, hp, adjoint_inner_left]
    abel
  -- a nonzero value at infinitely many indices contradicts `d → 0`
  have const_zero : ∀ (s : Set ℕ) (β : ℂ), s.Infinite → (∀ i ∈ s, d i = β) → β = 0 := by
    intro s β hs hsβ
    by_contra hβ
    have hev : ∀ᶠ n in atTop, ‖d n‖ < ‖β‖ :=
      (tendsto_zero_iff_norm_tendsto_zero.mp hdt).eventually (gt_mem_nhds (norm_pos_iff.mpr hβ))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    obtain ⟨i, hi, hiN⟩ := hs.exists_gt N
    have := hN i hiN.le
    rw [hsβ i hi] at this
    exact lt_irrefl _ this
  -- Case: `[D, K] = 0` gives a diagonal `K`, hence `K = 0`.
  have hxy : x ≠ 0 ∧ y ≠ 0 := by
    by_contra hcon
    have hoff : ∀ i j, i ≠ j → ⟪b i, K (b j)⟫ = 0 := by
      intro i j hij
      have h := hent i j
      have hxy0 : ⟪b i, x⟫ * ⟪y, b j⟫ = 0 := by
        rcases not_and_or.mp hcon with hx | hy
        · rw [not_not.mp hx, inner_zero_right, zero_mul]
        · rw [not_not.mp hy, inner_zero_left, mul_zero]
      rw [hxy0] at h
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (fun e => hij (hlam e)))
    have hcol : ∀ j, K (b j) = d j • b j := by
      intro j; apply b_ext b; intro i
      rw [inner_smul_right, b_inner]
      by_cases hij : i = j
      · subst hij; simp [hd]
      · simp [hij, hoff i j hij]
    have hrow : ∀ i w, ⟪b i, K w⟫ = d i * ⟪b i, w⟫ := by
      intro i w
      have hadj : (K†) (b i) = (starRingEnd ℂ) (d i) • b i := by
        apply b_ext b; intro j
        rw [adjoint_inner_right, inner_smul_right, b_inner, hcol, inner_smul_left, b_inner]
        by_cases hji : j = i
        · subst hji; simp
        · have : ¬ i = j := fun h => hji h.symm
          simp [hji, this]
      rw [← adjoint_inner_left, hadj, inner_smul_left]; simp
    -- the matrix of `[T, K]`
    have hB : ∀ i j, ⟪g, b j⟫ * ⟪b i, f⟫ =
        ⟪b i, u⟫ * ⟪v, b j⟫ * (d j - d i) := by
      intro i j
      have h := congrArg (fun z => ⟪b i, z⟫) (hN (b j))
      simp only [inner_add_right, inner_sub_right, inner_smul_right] at h
      have hpb : ⟪p, b j⟫ = d j * ⟪v, b j⟫ := by
        rw [hp, adjoint_inner_left, hcol, inner_smul_right]
      have hqb : ⟪b i, q⟫ = d i * ⟪b i, u⟫ := by rw [hq, hrow]
      have hxy0 : ⟪y, b j⟫ * ⟪b i, x⟫ = 0 := by
        rcases not_and_or.mp hcon with hx | hy
        · rw [not_not.mp hx, inner_zero_right, mul_zero]
        · rw [not_not.mp hy, inner_zero_left, zero_mul]
      rw [hxy0, zero_add, hpb, hqb] at h
      rw [h]; ring
    have hconst : ∀ i j, d i = d j := by
      intro i j
      have h1 := hB i j
      have h2 := hB j i
      have h3 := hB i i
      have h4 := hB j j
      simp only [sub_self, mul_zero] at h3 h4
      -- `(d j - d i)^2 U_i V_j U_j V_i = B_ij B_ji = B_ii B_jj = 0`
      have : (⟪b i, u⟫ * ⟪v, b j⟫ * (d j - d i)) * (⟪b j, u⟫ * ⟪v, b i⟫ * (d i - d j)) = 0 := by
        rw [← h1, ← h2]
        have : ⟪g, b j⟫ * ⟪b i, f⟫ * (⟪g, b i⟫ * ⟪b j, f⟫) =
            (⟪g, b i⟫ * ⟪b i, f⟫) * (⟪g, b j⟫ * ⟪b j, f⟫) := by ring
        rw [this, h3, zero_mul]
      have hU := hu i; have hV := hv j; have hU' := hu j; have hV' := hv i
      have : (d j - d i) * (d i - d j) = 0 := by
        have hne : ⟪b i, u⟫ * ⟪v, b j⟫ * (⟪b j, u⟫ * ⟪v, b i⟫) ≠ 0 := by
          apply mul_ne_zero (mul_ne_zero hU hV) (mul_ne_zero hU' hV')
        have e : (⟪b i, u⟫ * ⟪v, b j⟫ * (d j - d i)) * (⟪b j, u⟫ * ⟪v, b i⟫ * (d i - d j)) =
            (⟪b i, u⟫ * ⟪v, b j⟫ * (⟪b j, u⟫ * ⟪v, b i⟫)) * ((d j - d i) * (d i - d j)) := by ring
        rw [e] at this
        exact (mul_eq_zero.mp this).resolve_left hne
      rcases mul_eq_zero.mp this with h | h
      · exact (sub_eq_zero.mp h).symm
      · exact sub_eq_zero.mp h
    have hd0 : d 0 = 0 := const_zero Set.univ (d 0) Set.infinite_univ (fun i _ => hconst i 0)
    apply hK0
    ext w
    apply b_ext b; intro i
    rw [hrow, hconst i 0, hd0, zero_mul]
    simp
  obtain ⟨hx0, hy0⟩ := hxy
  -- independence facts
  have hxu : x ∉ Submodule.span ℂ {u} := by
    intro h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h
    have hc : c ≠ 0 := by rintro rfl; exact hx0 (zero_smul _ _)
    apply hy0; apply b_ext b; intro j
    have := hdiag j
    rw [inner_smul_right] at this
    rw [inner_zero_right, ← inner_conj_symm]
    have h' : ⟪y, b j⟫ = 0 :=
      (mul_eq_zero.mp this).resolve_left (mul_ne_zero hc (hu j))
    rw [h', map_zero]
  have hyv : y ∉ Submodule.span ℂ {v} := by
    intro h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h
    have hc : c ≠ 0 := by rintro rfl; exact hy0 (zero_smul _ _)
    apply hx0; apply b_ext b; intro j
    have := hdiag j
    rw [inner_smul_left] at this
    rw [inner_zero_right]
    have hcne : (starRingEnd ℂ) c * ⟪v, b j⟫ ≠ 0 := mul_ne_zero (by simpa using hc) (hv j)
    exact (mul_eq_zero.mp this).resolve_right hcne
  have hvy : v ∉ Submodule.span ℂ {y} := by
    intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    apply hx0; apply b_ext b; intro j
    have := hdiag j
    have hyj : ⟪y, b j⟫ ≠ 0 := by
      intro hyj; apply hv j; rw [← hc, inner_smul_left, hyj, mul_zero]
    rw [inner_zero_right]
    exact (mul_eq_zero.mp this).resolve_right hyj
  -- Step A: `p ∈ span {y, v}`
  have hpspan : p ∈ Submodule.span ℂ ({y, v} : Set H) := by
    by_contra hpn
    haveI : FiniteDimensional ℂ (Submodule.span ℂ ({y, v} : Set H)) :=
      FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
    obtain ⟨w, hw, hpw⟩ := exists_orth_inner_ne (Submodule.span ℂ ({y, v} : Set H)) p hpn
    have hyw : ⟪y, w⟫ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hw y (Submodule.subset_span (by simp))
    have hvw : ⟪v, w⟫ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hw v (Submodule.subset_span (by simp))
    have h1 := hN w
    rw [hyw, hvw, zero_smul, zero_smul, zero_add, sub_zero] at h1
    have hgw : ⟪g, w⟫ ≠ 0 := by
      intro h; rw [h, zero_smul] at h1
      exact hu0 ((smul_eq_zero.mp h1.symm).resolve_left hpw)
    have hf : f = (⟪p, w⟫ / ⟪g, w⟫) • u := by
      rw [div_eq_mul_inv, mul_comm, ← smul_smul, ← h1, smul_smul, inv_mul_cancel₀ hgw, one_smul]
    obtain ⟨w1, hy1, hv1⟩ := exists_dual y v hyv
    have h2 := hN w1
    rw [hy1, hv1, one_smul, zero_smul, sub_zero, hf, smul_smul] at h2
    apply hxu
    have : x = (⟪g, w1⟫ * (⟪p, w⟫ / ⟪g, w⟫) - ⟪p, w1⟫) • u := by
      rw [sub_smul, h2]; abel
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  obtain ⟨a, b', hab⟩ := Submodule.mem_span_pair.mp hpspan
  have hpw : ∀ w, ⟪p, w⟫ = (starRingEnd ℂ) a * ⟪y, w⟫ + (starRingEnd ℂ) b' * ⟪v, w⟫ := by
    intro w; rw [← hab, inner_add_left, inner_smul_left, inner_smul_left]
  -- Step B: `q = α x + β u`
  obtain ⟨w1, hy1, hv1⟩ := exists_dual y v hyv
  obtain ⟨w2, hv2, hy2⟩ := exists_dual v y hvy
  have hN1 := hN w1
  rw [hpw, hy1, hv1, one_smul, zero_smul, sub_zero, mul_one, mul_zero, add_zero] at hN1
  have hN2 := hN w2
  rw [hpw, hy2, hv2, one_smul, zero_smul, zero_add, mul_zero, mul_one, zero_add] at hN2
  have hxa : x + (starRingEnd ℂ) a • u ≠ 0 := by
    intro h; apply hxu
    rw [add_eq_zero_iff_eq_neg.mp h]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))
  have hg1 : ⟪g, w1⟫ ≠ 0 := by
    intro h; apply hxa; rw [← hN1, h, zero_smul]
  set κ := ⟪g, w2⟫ / ⟪g, w1⟫ with hκ
  have hqform : q = (-κ) • x + ((starRingEnd ℂ) b' - κ * (starRingEnd ℂ) a) • u := by
    have hf : f = (⟪g, w1⟫)⁻¹ • (x + (starRingEnd ℂ) a • u) := by
      rw [← hN1, smul_smul, inv_mul_cancel₀ hg1, one_smul]
    have : q = (starRingEnd ℂ) b' • u - ⟪g, w2⟫ • f := by rw [hN2]; abel
    rw [this, hf, smul_smul, smul_add, smul_smul]
    rw [hκ, div_eq_mul_inv]
    module
  set β := (starRingEnd ℂ) b' - κ * (starRingEnd ℂ) a
  set δc := (starRingEnd ℂ) b'
  -- Step C: diagonal values off the supports
  have hdS : ∀ i, ⟪b i, x⟫ = 0 → d i = β := by
    intro i hi
    have h1 := row_zero b lam hlam D hD K x y hDK i hi u
    have h2 : ⟪b i, q⟫ = β * ⟪b i, u⟫ := by
      rw [hqform, inner_add_right, inner_smul_right, inner_smul_right, hi, mul_zero, zero_add]
    rw [← hq] at h1
    rw [h1] at h2
    exact mul_right_cancel₀ (hu i) h2
  have hdR : ∀ j, ⟪y, b j⟫ = 0 → d j = δc := by
    intro j hj
    have h1 := col_zero b lam hlam D hD K x y hDK j hj
    have h2 : ⟪p, b j⟫ = δc * ⟪v, b j⟫ := by rw [hpw, hj, mul_zero, zero_add]
    have h3 : ⟪p, b j⟫ = d j * ⟪v, b j⟫ := by
      rw [hp, adjoint_inner_left, h1, inner_smul_right]
    rw [h3] at h2
    exact mul_right_cancel₀ (hv j) h2
  -- supports are infinite (finite supports give finite rank)
  set S := {i | ⟪b i, x⟫ ≠ 0}
  set R := {j | ⟪y, b j⟫ ≠ 0}
  have hSR : ∀ i, i ∈ S → i ∉ R := fun i hiS hiR => (mul_ne_zero hiS hiR) (hdiag i)
  have hfinrank : ¬ (NoEigen T ∧ NoEigen (T†)) → False := fun h => h ⟨hTn, hTsn⟩
  have hSinf : S.Infinite := by
    intro hSfin
    apply hfinrank
    -- `S` finite: the complement of `S` is infinite, so `β = 0` and rows off `S` vanish
    have hScinf : Sᶜ.Infinite := Set.Finite.infinite_compl hSfin
    have hβ : β = 0 := const_zero Sᶜ β hScinf (fun i hi => hdS i (not_not.mp hi))
    have hrange : FiniteDimensional ℂ (LinearMap.range (K : H →ₗ[ℂ] H)) := by
      haveI : FiniteDimensional ℂ (Submodule.span ℂ (b '' (hSfin.toFinset : Set ℕ))) :=
        FiniteDimensional.span_of_finite ℂ ((Finset.finite_toSet _).image _)
      refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (b '' (hSfin.toFinset : Set ℕ))) ?_
      rintro _ ⟨w, rfl⟩
      apply mem_span_of_coord_zero b hSfin.toFinset
      intro i hi
      have hiS : ⟪b i, x⟫ = 0 := by
        by_contra h; exact hi (hSfin.mem_toFinset.mpr h)
      show ⟪b i, K w⟫ = 0
      rw [row_zero b lam hlam D hD K x y hDK i hiS w]
      have : ⟪b i, K (b i)⟫ = 0 := by
        have := hdS i hiS; rw [hβ] at this; exact this
      rw [this, zero_mul]
    rcases eigen_of_finiteRank T K hK0 hrange f g hcomm with h | h
    · exact fun hh => h hh.1
    · exact fun hh => h hh.2
  have hRinf : R.Infinite := by
    intro hRfin
    apply hfinrank
    have hRcinf : Rᶜ.Infinite := Set.Finite.infinite_compl hRfin
    have hδ : δc = 0 := const_zero Rᶜ δc hRcinf (fun j hj => hdR j (not_not.mp hj))
    have hKcol : ∀ j, j ∉ hRfin.toFinset → K (b j) = 0 := by
      intro j hj
      have hjR : ⟪y, b j⟫ = 0 := by
        by_contra h; exact hj (hRfin.mem_toFinset.mpr h)
      rw [col_zero b lam hlam D hD K x y hDK j hjR]
      have : ⟪b j, K (b j)⟫ = 0 := by
        have := hdR j hjR; rw [hδ] at this; exact this
      rw [this, zero_smul]
    have hrange : FiniteDimensional ℂ (LinearMap.range (K : H →ₗ[ℂ] H)) := by
      haveI : FiniteDimensional ℂ
          (Submodule.span ℂ ((fun j => K (b j)) '' (hRfin.toFinset : Set ℕ))) :=
        FiniteDimensional.span_of_finite ℂ ((Finset.finite_toSet _).image _)
      refine Submodule.finiteDimensional_of_le
        (S₂ := Submodule.span ℂ ((fun j => K (b j)) '' (hRfin.toFinset : Set ℕ))) ?_
      rintro _ ⟨w, rfl⟩
      have hs := (hasSum_vec b w).mapL K
      have hfin : HasSum (fun j => K (⟪b j, w⟫ • b j))
          (∑ j ∈ hRfin.toFinset, K (⟪b j, w⟫ • b j)) :=
        hasSum_sum_of_ne_finset_zero (fun j hj => by rw [map_smul, hKcol j hj, smul_zero])
      change K w ∈ _
      rw [hs.unique hfin]
      exact Submodule.sum_mem _ fun j hj => by
        rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    rcases eigen_of_finiteRank T K hK0 hrange f g hcomm with h | h
    · exact fun hh => h hh.1
    · exact fun hh => h hh.2
  -- `β = 0` and `δc = 0`
  have hβ : β = 0 := const_zero R β hRinf (fun i hi => hdS i (by
    by_contra h; exact hSR i h hi))
  have hδ : δc = 0 := const_zero S δc hSinf (fun j hj => hdR j (by
    by_contra h; exact hSR j hj h))
  refine ⟨hx0, hy0, hdiag, ?_, hSinf, hRinf, -κ, (starRingEnd ℂ) a, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : ⟪b i, x⟫ = 0
    · have := hdS i hi; rw [hβ] at this; exact this
    · have hiR : ⟪y, b i⟫ = 0 := by
        have := hdiag i; exact (mul_eq_zero.mp this).resolve_left hi
      have := hdR i hiR; rw [hδ] at this; exact this
  · -- `α c = 0` from `β = δc - κ c` with `β = δc = 0`
    have : β = δc - κ * (starRingEnd ℂ) a := rfl
    rw [hβ, hδ, zero_sub, eq_comm, neg_eq_zero] at this
    rw [neg_mul, this, neg_zero]
  · rw [hqform, hβ, zero_smul, add_zero]
  · intro w
    rw [← adjoint_inner_left, ← hp, hpw, hδ, zero_mul, add_zero]

/-- `y ⊥ D^m u` for all `m` implies `y ⊥ T^m u` for all `m`. -/
theorem orth_T_of_orth_D (D : H →L[ℂ] H) (u v : H) (T : H →L[ℂ] H)
    (hT : ∀ z, T z = D z + ⟪v, z⟫ • u) (y : H) (h : ∀ m : ℕ, ⟪y, (D ^ m) u⟫ = 0) :
    ∀ m : ℕ, ⟪y, (T ^ m) u⟫ = 0 := by
  set S := Submodule.span ℂ (Set.range fun m : ℕ => (D ^ m) u)
  have hDS : ∀ z ∈ S, D z ∈ S := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨m, rfl⟩ := hz
      exact Submodule.subset_span ⟨m + 1, by
        show (D ^ (m + 1)) u = D ((D ^ m) u)
        rw [pow_succ', ContinuousLinearMap.mul_apply]⟩
    | zero => simp
    | add a c _ _ ha hc => rw [map_add]; exact S.add_mem ha hc
    | smul r a _ ha => rw [map_smul]; exact S.smul_mem r ha
  have huS : u ∈ S := Submodule.subset_span ⟨0, by simp⟩
  have hTS : ∀ m : ℕ, (T ^ m) u ∈ S := by
    intro m
    induction m with
    | zero => simpa using huS
    | succ m ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, hT]
      exact S.add_mem (hDS _ ih) (S.smul_mem _ huS)
  have hyS : ∀ z ∈ S, ⟪y, z⟫ = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨m, rfl⟩ := hz; exact h m
    | zero => simp
    | add a c _ _ ha hc => rw [inner_add_right, ha, hc, add_zero]
    | smul r a _ ha => rw [inner_smul_right, ha, mul_zero]
  exact fun m => hyS _ (hTS m)

/-- **Theorem 4.1** (moment obstruction). In the cyclic regime there is no compact witness with
`rank [D, K] ≤ 1`. -/
theorem pearcy_moment_obstruction (b : HilbertBasis ℕ ℂ H) (lam : ℕ → ℂ) (hlam : Function.Injective lam)
    (D : H →L[ℂ] H) (hD : ∀ i, D (b i) = lam i • b i)
    (u v : H) (hu : ∀ i, ⟪b i, u⟫ ≠ 0) (hv : ∀ i, ⟪v, b i⟫ ≠ 0)
    (T : H →L[ℂ] H) (hT : ∀ z, T z = D z + ⟪v, z⟫ • u) (hTn : NoEigen T) (hTsn : NoEigen (T†))
    (K : H →L[ℂ] H) (hK : IsCompactOperator K) (hK0 : K ≠ 0) (x y : H)
    (hDK : ∀ w, D (K w) - K (D w) = ⟪y, w⟫ • x) (f g : H)
    (hcomm : ∀ w, T (K w) - K (T w) = ⟪g, w⟫ • f) :
    ¬ IsCyclicVec T u ∨ ¬ IsCyclicVec (T†) v := by
  obtain ⟨hx0, hy0, -, -, -, -, α, c, hαc, hKu, hKv⟩ :=
    pearcy_structure b lam hlam D hD u v hu hv T hT hTn hTsn K hK hK0 x y hDK f g hcomm
  have hmom := RankOne.moment_dichotomy (D : End ℂ H) (K : End ℂ H) x y u v α c
    (fun w => hDK w) hKu hKv hαc
  have hpow : ∀ (S : H →L[ℂ] H) (m : ℕ) (z : H), ((S : End ℂ H) ^ m) z = (S ^ m) z := by
    intro S m z
    induction m generalizing z with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, ContinuousLinearMap.mul_apply]
      rfl
  rcases hmom with h | h
  · left
    intro hcyc
    apply hy0
    exact hcyc y (orth_T_of_orth_D D u v T hT y (fun m => by rw [← hpow]; exact h m))
  · right
    intro hcyc
    apply hx0
    -- `⟪v, D^k x⟫ = 0` gives `x ⊥ (T†)^k v`
    have hTs : ∀ z, (T†) z = (D†) z + ⟪u, z⟫ • v := by
      intro z
      apply ext_inner_left ℂ; intro w
      rw [adjoint_inner_right, hT, inner_add_right, adjoint_inner_right, inner_add_left,
        inner_smul_left, inner_smul_right, inner_conj_symm]
      ring
    have h' : ∀ m : ℕ, ⟪x, ((D†) ^ m) v⟫ = 0 := by
      intro m
      have hm : ⟪v, (D ^ m) x⟫ = 0 := by rw [← hpow]; exact h m
      have hadjpow : ∀ (n : ℕ) (a c : H), ⟪((D†) ^ n) a, c⟫ = ⟪a, (D ^ n) c⟫ := by
        intro n
        induction n with
        | zero => intro a c; rfl
        | succ n ih =>
          intro a c
          rw [pow_succ, ContinuousLinearMap.mul_apply, ih, pow_succ',
            ContinuousLinearMap.mul_apply, adjoint_inner_left]
      rw [← inner_conj_symm, hadjpow, hm, map_zero]
    have hD' : ∀ i, (D†) (b i) = (starRingEnd ℂ) (lam i) • b i := adjoint_D_basis b lam D hD
    exact hcyc x (orth_T_of_orth_D (D†) v u (T†) hTs x h')

/-- **Converse of Proposition 3.1.** If `[D, K] = x ⊗ y`, `K u = α x` and `K* v = γ y` (written
`⟪v, K w⟫ = c ⟪y, w⟫`), then `[T, K] = x ⊗ y + c (u ⊗ y) - α (x ⊗ v)`. -/
theorem pearcy_converse (D : H →L[ℂ] H) (u v : H) (T : H →L[ℂ] H)
    (hT : ∀ z, T z = D z + ⟪v, z⟫ • u) (K : H →L[ℂ] H) (x y : H) (hDK : ∀ w, D (K w) - K (D w) = ⟪y, w⟫ • x)
    (α c : ℂ) (hKu : K u = α • x) (hKv : ∀ w, ⟪v, K w⟫ = c * ⟪y, w⟫) (w : H) :
    T (K w) - K (T w) = ⟪y, w⟫ • (x + c • u) - (α * ⟪v, w⟫) • x := by
  rw [hT, hT, map_add, map_smul, hKu, hKv, ← sub_sub, add_sub_right_comm, hDK]
  rw [smul_add, smul_smul, smul_smul, mul_comm (⟪y, w⟫) c, mul_comm α]

end Main

end MathFormal.Subspace.Pearcy
