import MathFormal.Subspace.HSOperator
import MathFormal.Subspace.Circle

/-!
# Theorem 5.1: witnesses from separated non-cyclicity data

If `y ⊥ p(D) u` with `y` supported on eigenvalues in a compact `Ω₁`, and `x ⊥ p(D*) v` with `x`
supported on eigenvalues in a disjoint compact `Ω₂`, both complements preconnected, then the Cauchy
block `x_i ȳ_j / (λ_i - λ_j)` is a compact operator `K ≠ 0` with `[T, K] = x ⊗ y`; hence `T` has a
nontrivial closed hyperinvariant subspace.
-/

open Filter Topology ContinuousLinearMap Metric
open scoped InnerProduct

namespace MathFormal.Subspace.Pearcy

/-- Cauchy transforms of atomic measures with vanishing moments vanish far out. -/
theorem cauchy_eq_zero_far (a : ℕ → ℂ) (ha : Summable fun j => ‖a j‖) (ζ : ℕ → ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hζ : ∀ j, ‖ζ j‖ ≤ M) (hmom : ∀ m : ℕ, ∑' j, a j * ζ j ^ m = 0) (w : ℂ)
    (hw : M < ‖w‖) : ∑' j, a j / (w - ζ j) = 0 := by
  have hwpos : 0 < ‖w‖ := lt_of_le_of_lt hM hw
  have hw0 : w ≠ 0 := norm_pos_iff.mp hwpos
  set ρ : ℝ := M / ‖w‖ with hρ
  have hρ1 : ρ < 1 := (div_lt_one hwpos).mpr hw
  have hρ0 : 0 ≤ ρ := div_nonneg hM (norm_nonneg _)
  have hq : ∀ j, ‖ζ j / w‖ ≤ ρ := by
    intro j; rw [norm_div]; exact div_le_div_of_nonneg_right (hζ j) (norm_nonneg _)
  have hq1 : ∀ j, ‖ζ j / w‖ < 1 := fun j => lt_of_le_of_lt (hq j) hρ1
  have hterm : ∀ j, HasSum (fun m : ℕ => a j * ζ j ^ m / w ^ (m + 1)) (a j / (w - ζ j)) := by
    intro j
    have hne : w - ζ j ≠ 0 := by
      intro h
      have : ‖ζ j / w‖ = 1 := by rw [← sub_eq_zero.mp h, div_self hw0, norm_one]
      linarith [hq1 j]
    have hg := (hasSum_geometric_of_norm_lt_one (hq1 j)).mul_left (a j / w)
    have e1 : (fun m : ℕ => a j / w * (ζ j / w) ^ m) =
        fun m : ℕ => a j * ζ j ^ m / w ^ (m + 1) := by
      funext m; rw [div_pow, pow_succ]; field_simp
    have e2 : a j / w * (1 - ζ j / w)⁻¹ = a j / (w - ζ j) := by
      have : (1 : ℂ) - ζ j / w = (w - ζ j) / w := by field_simp
      rw [this, inv_div]; field_simp
    rw [e1, e2] at hg
    exact hg
  have hnorm : ∀ j m, ‖a j * ζ j ^ m / w ^ (m + 1)‖ ≤ ‖a j‖ * (ρ ^ m * ‖w‖⁻¹) := by
    intro j m
    rw [norm_div, norm_mul, norm_pow, norm_pow, pow_succ, div_eq_mul_inv, mul_inv]
    have h1 : ‖ζ j‖ ^ m * (‖w‖ ^ m)⁻¹ = ‖ζ j / w‖ ^ m := by rw [norm_div, div_pow, div_eq_mul_inv]
    calc ‖a j‖ * ‖ζ j‖ ^ m * ((‖w‖ ^ m)⁻¹ * ‖w‖⁻¹)
        = ‖a j‖ * (‖ζ j / w‖ ^ m * ‖w‖⁻¹) := by rw [← h1]; ring
      _ ≤ ‖a j‖ * (ρ ^ m * ‖w‖⁻¹) := by
          gcongr
          exact hq j
  have hgeo : Summable (fun m : ℕ => ρ ^ m * ‖w‖⁻¹) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_right _
  have hprod : Summable (fun p : ℕ × ℕ => ‖a p.1‖ * (ρ ^ p.2 * ‖w‖⁻¹)) :=
    Summable.mul_of_nonneg (f := fun j => ‖a j‖) (g := fun m => ρ ^ m * ‖w‖⁻¹) ha hgeo
      (fun _ => norm_nonneg _) (fun _ => by positivity)
  have hsum2 : Summable (fun p : ℕ × ℕ => a p.1 * ζ p.1 ^ p.2 / w ^ (p.2 + 1)) :=
    Summable.of_norm_bounded hprod (fun p => hnorm p.1 p.2)
  have hcol : ∀ m : ℕ, Summable (fun j => a j * ζ j ^ m / w ^ (m + 1)) := by
    intro m
    exact Summable.of_norm_bounded (ha.mul_right (ρ ^ m * ‖w‖⁻¹)) (fun j => hnorm j m)
  have hcomm : ∑' (m : ℕ) (j : ℕ), a j * ζ j ^ m / w ^ (m + 1) =
      ∑' (j : ℕ) (m : ℕ), a j * ζ j ^ m / w ^ (m + 1) :=
    hsum2.tsum_comm' (fun j => (hterm j).summable) hcol
  calc ∑' j, a j / (w - ζ j) = ∑' j, ∑' m, a j * ζ j ^ m / w ^ (m + 1) :=
        tsum_congr fun j => (hterm j).tsum_eq.symm
    _ = ∑' m, ∑' j, a j * ζ j ^ m / w ^ (m + 1) := hcomm.symm
    _ = ∑' m, (∑' j, a j * ζ j ^ m) / w ^ (m + 1) := by
        congr 1; funext m; rw [tsum_div_const]
    _ = 0 := by simp [hmom]

set_option maxHeartbeats 400000 in
/-- A Cauchy transform supported in a compact set `Ω`, with vanishing moments, vanishes on the
(preconnected) complement of `Ω`. -/
theorem cauchy_eq_zero_off (a : ℕ → ℂ) (ha : Summable fun j => ‖a j‖) (ζ : ℕ → ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hζ : ∀ j, ‖ζ j‖ ≤ M) (hmom : ∀ m : ℕ, ∑' j, a j * ζ j ^ m = 0)
    (Ω : Set ℂ) (hΩ : IsCompact Ω) (hΩc : IsPreconnected Ωᶜ) (hsupp : ∀ j, a j ≠ 0 → ζ j ∈ Ω)
    (z : ℂ) (hz : z ∉ Ω) : ∑' j, a j / (z - ζ j) = 0 := by
  set F : ℂ → ℂ := fun z => ∑' j, a j / (z - ζ j)
  have hU : IsOpen Ωᶜ := hΩ.isClosed.isOpen_compl
  -- `F` is differentiable on the complement
  have hdiff : DifferentiableOn ℂ F Ωᶜ := by
    intro z0 hz0
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z0 hz0
    have hfar : ∀ z ∈ ball z0 (ε / 2), ∀ q ∈ Ω, ε / 2 ≤ ‖z - q‖ := by
      intro z hzb q hq
      have hq' : q ∉ ball z0 ε := fun h => hball h hq
      have h1 : ε ≤ dist q z0 := by
        by_contra h; exact hq' (mem_ball.mpr (lt_of_not_ge h))
      have h2 : dist z z0 < ε / 2 := mem_ball.mp hzb
      have h3 := dist_triangle q z z0
      rw [← dist_eq_norm, dist_comm z q]
      linarith
    have hloc : DifferentiableOn ℂ F (ball z0 (ε / 2)) := by
      have hterm : ∀ j, DifferentiableOn ℂ (fun z : ℂ => a j / (z - ζ j)) (ball z0 (ε / 2)) := by
        intro j
        by_cases haj : a j = 0
        · simp only [haj, zero_div]; exact differentiableOn_const 0
        · intro z hzb
          have hne : z - ζ j ≠ 0 := by
            have := hfar z hzb (ζ j) (hsupp j haj)
            intro h; rw [h, norm_zero] at this; linarith
          exact ((differentiableAt_const (a j)).div
            ((differentiableAt_id (𝕜 := ℂ) (x := z)).sub_const (ζ j)) hne).differentiableWithinAt
      have hbd : ∀ (j : ℕ) (z : ℂ), z ∈ ball z0 (ε / 2) → ‖a j / (z - ζ j)‖ ≤ ‖a j‖ / (ε / 2) := by
        intro j z hzb
        by_cases haj : a j = 0
        · rw [haj, zero_div, norm_zero]; positivity
        · rw [norm_div]
          exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
            (hfar z hzb (ζ j) (hsupp j haj))
      show DifferentiableOn ℂ (fun w => ∑' j, a j / (w - ζ j)) (ball z0 (ε / 2))
      exact Complex.differentiableOn_tsum_of_summable_norm (F := fun j z => a j / (z - ζ j))
        (ha.div_const _) hterm isOpen_ball hbd
    exact (hloc z0 (mem_ball_self (by positivity))).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z0 (by positivity)))
  have hana : AnalyticOnNhd ℂ F Ωᶜ := hdiff.analyticOnNhd hU
  -- a far-out point where `F` vanishes nearby
  obtain ⟨R, hR⟩ := hΩ.isBounded.subset_closedBall 0
  set z₀ : ℂ := ((max M R + 2 : ℝ) : ℂ)
  have hz₀n : ‖z₀‖ = max M R + 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hz₀ : z₀ ∈ Ωᶜ := by
    intro h
    have := hR h
    rw [mem_closedBall, dist_zero_right, hz₀n] at this
    linarith [le_max_right M R]
  have hev : F =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [ball_mem_nhds z₀ one_pos] with z hzb
    rw [mem_ball, dist_eq_norm] at hzb
    have hzM : M < ‖z‖ := by
      have := norm_sub_norm_le z₀ z
      rw [norm_sub_rev] at hzb
      linarith [le_max_left M R]
    exact cauchy_eq_zero_far a ha ζ M hM hζ hmom z hzM
  have := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩc hz₀ hev
  exact this hz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "⟪" a ", " b "⟫" => @inner ℂ _ _ a b

/-- Coordinates of `K z` from the matrix of `K`. -/
theorem hasSum_row (b : HilbertBasis ℕ ℂ H) (K : H →L[ℂ] H) (i : ℕ) (z : H) :
    HasSum (fun j => ⟪b i, K (b j)⟫ * ⟪b j, z⟫) ⟪b i, K z⟫ := by
  have hs := (hasSum_vec b z).mapL K
  have := hs.mapL (innerSL ℂ (b i))
  simp only [innerSL_apply_apply, map_smul, inner_smul_right] at this
  convert this using 1; funext j; ring

/-- Summability of a product of coordinate sequences. -/
theorem summable_coord_mul (b : HilbertBasis ℕ ℂ H) (z w : H) :
    Summable fun j => ‖⟪z, b j⟫ * ⟪b j, w⟫‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    (((parseval b z).summable.add (parseval b w).summable).mul_left (1 / 2))
  rw [norm_mul, norm_inner_symm z (b j)]
  nlinarith [sq_nonneg (‖⟪b j, z⟫‖ - ‖⟪b j, w⟫‖), norm_nonneg ⟪b j, z⟫, norm_nonneg ⟪b j, w⟫]

/-- Diagonal eigenvalues are bounded by `‖D‖`. -/
theorem norm_lam_le (b : HilbertBasis ℕ ℂ H) (lam : ℕ → ℂ) (D : H →L[ℂ] H)
    (hD : ∀ i, D (b i) = lam i • b i) (i : ℕ) : ‖lam i‖ ≤ ‖D‖ := by
  have h := D.le_opNorm (b i)
  rw [hD, norm_smul, b.orthonormal.1, mul_one, mul_one] at h
  exact h

/-- Moments of `D` in coordinates. -/
theorem moment_coord (b : HilbertBasis ℕ ℂ H) (lam : ℕ → ℂ) (D : H →L[ℂ] H)
    (hD : ∀ i, D (b i) = lam i • b i) (y u : H) (m : ℕ) :
    ∑' j, (⟪y, b j⟫ * ⟪b j, u⟫) * lam j ^ m = ⟪y, (D ^ m) u⟫ := by
  have hDm : ∀ i, ⟪b i, (D ^ m) u⟫ = lam i ^ m * ⟪b i, u⟫ := by
    induction m with
    | zero => intro i; simp
    | succ m ih =>
      intro i
      rw [pow_succ', ContinuousLinearMap.mul_apply, inner_D b lam D hD, ih, pow_succ']; ring
  rw [← (hasSum_coord b y ((D ^ m) u)).tsum_eq]
  congr 1; funext j; rw [hDm]; ring

/-- `T = D + u ⊗ v` is not scalar. -/
theorem not_scalar (b : HilbertBasis ℕ ℂ H) (lam : ℕ → ℂ) (D : H →L[ℂ] H)
    (hD : ∀ i, D (b i) = lam i • b i) (u v : H) (hu : ∀ i, ⟪b i, u⟫ ≠ 0)
    (hv : ∀ i, ⟪v, b i⟫ ≠ 0) (T : H →L[ℂ] H) (hT : ∀ z, T z = D z + ⟪v, z⟫ • u) :
    ∀ c : ℂ, T ≠ c • 1 := by
  intro c hc
  have h0 : ⟪b 1, T (b 0)⟫ = ⟪b 1, (c • (1 : H →L[ℂ] H)) (b 0)⟫ := by rw [hc]
  rw [hT, hD, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_add_right,
    inner_smul_right, inner_smul_right, inner_smul_right, b_inner] at h0
  simp only [show (1 : ℕ) ≠ 0 from one_ne_zero, if_false, mul_zero, zero_add] at h0
  exact mul_ne_zero (hv 0) (hu 1) h0

/-- **Theorem 5.1.** -/
theorem separated_witness (b : HilbertBasis ℕ ℂ H) (lam : ℕ → ℂ) (hlam : Function.Injective lam)
    (D : H →L[ℂ] H) (hD : ∀ i, D (b i) = lam i • b i)
    (u v : H) (hu : ∀ i, ⟪b i, u⟫ ≠ 0) (hv : ∀ i, ⟪v, b i⟫ ≠ 0)
    (T : H →L[ℂ] H) (hT : ∀ z, T z = D z + ⟪v, z⟫ • u)
    (Ω₁ Ω₂ : Set ℂ) (hΩ₁ : IsCompact Ω₁) (hΩ₂ : IsCompact Ω₂) (hdisj : Disjoint Ω₁ Ω₂)
    (hc₁ : IsPreconnected Ω₁ᶜ) (hc₂ : IsPreconnected Ω₂ᶜ)
    (x y : H) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hxS : ∀ i, lam i ∉ Ω₂ → ⟪b i, x⟫ = 0) (hyR : ∀ j, lam j ∉ Ω₁ → ⟪y, b j⟫ = 0)
    (hyu : ∀ m : ℕ, ⟪y, (D ^ m) u⟫ = 0) (hxv : ∀ m : ℕ, ⟪v, (D ^ m) x⟫ = 0) :
    ∃ K : H →L[ℂ] H, IsCompactOperator K ∧ K ≠ 0 ∧
      ∀ w, T (K w) - K (T w) = ⟪y, w⟫ • x := by
  -- a positive separation distance
  have hsep : ∃ d > 0, ∀ p ∈ Ω₂, ∀ q ∈ Ω₁, d ≤ ‖p - q‖ := by
    by_cases hne : (Ω₂ ×ˢ Ω₁).Nonempty
    · obtain ⟨pq, hpq, hmin⟩ := (hΩ₂.prod hΩ₁).exists_isMinOn hne
        (continuous_fst.sub continuous_snd).norm.continuousOn
      refine ⟨‖pq.1 - pq.2‖, norm_pos_iff.mpr ?_, fun p hp q hq => hmin (Set.mk_mem_prod hp hq)⟩
      rw [sub_ne_zero]
      intro h
      exact Set.disjoint_left.mp hdisj (h ▸ (Set.mem_prod.mp hpq).2) (Set.mem_prod.mp hpq).1
    · refine ⟨1, one_pos, fun p hp q hq => ?_⟩
      exact absurd ⟨(p, q), Set.mk_mem_prod hp hq⟩ hne
  obtain ⟨d, hd, hdist⟩ := hsep
  -- the matrix
  set c : ℕ → ℕ → ℂ := fun i j => ⟪b i, x⟫ * ⟪y, b j⟫ / (lam i - lam j) with hcdef
  have hcbound : ∀ i j, ‖c i j‖ ≤ (‖⟪b i, x⟫‖ / d) * ‖⟪y, b j⟫‖ := by
    intro i j
    by_cases hxi : ⟪b i, x⟫ = 0
    · simp [hcdef, hxi]
    by_cases hyj : ⟪y, b j⟫ = 0
    · simp [hcdef, hyj]
    have hi : lam i ∈ Ω₂ := by by_contra h; exact hxi (hxS i h)
    have hj : lam j ∈ Ω₁ := by by_contra h; exact hyj (hyR j h)
    have hdij := hdist _ hi _ hj
    simp only [hcdef, norm_div, norm_mul]
    rw [div_le_iff₀ (lt_of_lt_of_le hd hdij)]
    calc ‖⟪b i, x⟫‖ * ‖⟪y, b j⟫‖ = ‖⟪b i, x⟫‖ / d * ‖⟪y, b j⟫‖ * d := by field_simp
      _ ≤ ‖⟪b i, x⟫‖ / d * ‖⟪y, b j⟫‖ * ‖lam i - lam j‖ := by gcongr
  have hA : Summable fun i => (‖⟪b i, x⟫‖ / d) ^ 2 := by
    simp_rw [div_pow]; exact (parseval b x).summable.div_const _
  have hB : Summable fun j => ‖⟪y, b j⟫‖ ^ 2 := by
    refine (parseval b y).summable.congr fun j => ?_
    rw [norm_inner_symm]
  obtain ⟨K, hKc, hKent⟩ := hs_operator b c (fun i => ‖⟪b i, x⟫‖ / d) (fun j => ‖⟪y, b j⟫‖)
    (fun _ => by positivity) (fun _ => norm_nonneg _) hA hB hcbound
  -- the commutator with `D`
  have hentry : ∀ i j, (lam i - lam j) * c i j = ⟪b i, x⟫ * ⟪y, b j⟫ := by
    intro i j
    by_cases hij : lam i = lam j
    · rw [hij, sub_self, zero_mul]
      by_cases hxi : ⟪b i, x⟫ = 0
      · rw [hxi, zero_mul]
      · have hi : lam i ∈ Ω₂ := by by_contra h; exact hxi (hxS i h)
        have hj : lam j ∉ Ω₁ := fun h => Set.disjoint_left.mp hdisj h (hij ▸ hi)
        rw [hyR j hj, mul_zero]
    · simp only [hcdef]; field_simp [sub_ne_zero.mpr hij]
  have hDK : ∀ w, D (K w) - K (D w) = ⟪y, w⟫ • x := by
    intro w
    apply b_ext b; intro i
    rw [inner_sub_right, inner_D b lam D hD, inner_smul_right]
    have h1 := (hasSum_row b K i w)
    have h2 := (hasSum_row b K i (D w))
    rw [← h1.tsum_eq, ← h2.tsum_eq, ← tsum_mul_left]
    simp_rw [hKent, inner_D b lam D hD]
    have hs1 : Summable fun j => lam i * (c i j * ⟪b j, w⟫) :=
      (h1.summable.congr fun j => by rw [hKent]).mul_left _
    have hs2 : Summable fun j => c i j * (lam j * ⟪b j, w⟫) :=
      h2.summable.congr fun j => by rw [hKent, inner_D b lam D hD]
    rw [← hs1.tsum_sub hs2]
    have : ∀ j, lam i * (c i j * ⟪b j, w⟫) - c i j * (lam j * ⟪b j, w⟫) =
        ⟪b i, x⟫ * (⟪y, b j⟫ * ⟪b j, w⟫) := by
      intro j
      have := hentry i j
      linear_combination ⟪b j, w⟫ * this
    rw [tsum_congr this, tsum_mul_left, (hasSum_coord b y w).tsum_eq, mul_comm]
  -- `K u = 0`
  have hMbd : ∀ j, ‖lam j‖ ≤ ‖D‖ := norm_lam_le b lam D hD
  have hKu : K u = 0 := by
    apply b_ext b; intro i
    rw [inner_zero_right, ← (hasSum_row b K i u).tsum_eq]
    simp_rw [hKent, hcdef]
    by_cases hxi : ⟪b i, x⟫ = 0
    · simp [hxi]
    have hi : lam i ∈ Ω₂ := by by_contra h; exact hxi (hxS i h)
    have hiΩ₁ : lam i ∉ Ω₁ := fun h => Set.disjoint_left.mp hdisj h hi
    have hF := cauchy_eq_zero_off (fun j => ⟪y, b j⟫ * ⟪b j, u⟫) (summable_coord_mul b y u) lam
      ‖D‖ (norm_nonneg _) hMbd (fun m => by rw [moment_coord b lam D hD]; exact hyu m)
      Ω₁ hΩ₁ hc₁ (fun j hj => by
        by_contra h; exact hj (by rw [hyR j h, zero_mul])) (lam i) hiΩ₁
    have : ∀ j, ⟪b i, x⟫ * ⟪y, b j⟫ / (lam i - lam j) * ⟪b j, u⟫ =
        ⟪b i, x⟫ * (⟪y, b j⟫ * ⟪b j, u⟫ / (lam i - lam j)) := by intro j; ring
    rw [tsum_congr this, tsum_mul_left, hF, mul_zero]
  -- `⟪v, K w⟫ = 0`
  have hKv : ∀ w, ⟪v, K w⟫ = 0 * ⟪y, w⟫ := by
    have hcol : ∀ j, ⟪v, K (b j)⟫ = 0 := by
      intro j
      have hs := (hasSum_coord b v (K (b j)))
      rw [← hs.tsum_eq]
      simp_rw [hKent, hcdef]
      by_cases hyj : ⟪y, b j⟫ = 0
      · simp [hyj]
      have hj : lam j ∈ Ω₁ := by by_contra h; exact hyj (hyR j h)
      have hjΩ₂ : lam j ∉ Ω₂ := fun h => Set.disjoint_left.mp hdisj hj h
      have hG := cauchy_eq_zero_off (fun i => ⟪v, b i⟫ * ⟪b i, x⟫) (summable_coord_mul b v x) lam
        ‖D‖ (norm_nonneg _) hMbd (fun m => by rw [moment_coord b lam D hD]; exact hxv m)
        Ω₂ hΩ₂ hc₂ (fun i hi => by
          by_contra h; exact hi (by rw [hxS i h, mul_zero])) (lam j) hjΩ₂
      have : ∀ i, ⟪v, b i⟫ * (⟪b i, x⟫ * ⟪y, b j⟫ / (lam i - lam j)) =
          -⟪y, b j⟫ * (⟪v, b i⟫ * ⟪b i, x⟫ / (lam j - lam i)) := by
        intro i
        by_cases hij : lam i = lam j
        · rw [hij, sub_self, div_zero, div_zero]; ring
        · have h1 : lam i - lam j ≠ 0 := sub_ne_zero.mpr hij
          have h2 : lam j - lam i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
          field_simp
          ring
      rw [tsum_congr this, tsum_mul_left, hG, mul_zero]
    intro w
    rw [zero_mul, ← (hasSum_coord b v (K w)).tsum_eq]
    have hrow : ∀ i, ⟪b i, K w⟫ = ∑' j, ⟪b i, K (b j)⟫ * ⟪b j, w⟫ :=
      fun i => (hasSum_row b K i w).tsum_eq.symm
    -- `⟪v, K w⟫ = ⟪K† v, w⟫` and `K† v = 0` coordinatewise
    have hadj : (K†) v = 0 := by
      apply b_ext b; intro j
      rw [inner_zero_right, adjoint_inner_right, ← inner_conj_symm, hcol j, map_zero]
    rw [(hasSum_coord b v (K w)).tsum_eq, ← adjoint_inner_left, hadj, inner_zero_left]
  -- conclude
  have hK0 : K ≠ 0 := by
    intro hK
    -- pick `i` with `x_i ≠ 0` and `j` with `y_j ≠ 0`
    obtain ⟨i, hi⟩ : ∃ i, ⟪b i, x⟫ ≠ 0 := by
      by_contra h; push Not at h
      exact hx0 (b_ext b fun i => by rw [h i, inner_zero_right])
    obtain ⟨j, hj⟩ : ∃ j, ⟪y, b j⟫ ≠ 0 := by
      by_contra h; push Not at h
      exact hy0 (b_ext b fun j => by rw [inner_zero_right, ← inner_conj_symm, h j, map_zero])
    have hli : lam i ∈ Ω₂ := by by_contra h; exact hi (hxS i h)
    have hlj : lam j ∈ Ω₁ := by by_contra h; exact hj (hyR j h)
    have hne : lam i - lam j ≠ 0 := by
      rw [sub_ne_zero]; intro h; exact Set.disjoint_left.mp hdisj (h ▸ hlj) hli
    have := hKent i j
    rw [hK, zero_apply, inner_zero_right] at this
    simp only [hcdef] at this
    exact div_ne_zero (mul_ne_zero hi hj) hne this.symm
  refine ⟨K, hKc, hK0, fun w => ?_⟩
  have := pearcy_converse D u v T hT K x y hDK 0 0 (by rw [hKu, zero_smul]) hKv w
  rw [this]; simp

/-- **Theorem 5.1, conclusion.** Such a `T` has a nontrivial closed hyperinvariant subspace. -/
theorem separated_hyperinvariant (b : HilbertBasis ℕ ℂ H) (lam : ℕ → ℂ)
    (hlam : Function.Injective lam)
    (D : H →L[ℂ] H) (hD : ∀ i, D (b i) = lam i • b i)
    (u v : H) (hu : ∀ i, ⟪b i, u⟫ ≠ 0) (hv : ∀ i, ⟪v, b i⟫ ≠ 0)
    (T : H →L[ℂ] H) (hT : ∀ z, T z = D z + ⟪v, z⟫ • u)
    (Ω₁ Ω₂ : Set ℂ) (hΩ₁ : IsCompact Ω₁) (hΩ₂ : IsCompact Ω₂) (hdisj : Disjoint Ω₁ Ω₂)
    (hc₁ : IsPreconnected Ω₁ᶜ) (hc₂ : IsPreconnected Ω₂ᶜ)
    (x y : H) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hxS : ∀ i, lam i ∉ Ω₂ → ⟪b i, x⟫ = 0) (hyR : ∀ j, lam j ∉ Ω₁ → ⟪y, b j⟫ = 0)
    (hyu : ∀ m : ℕ, ⟪y, (D ^ m) u⟫ = 0) (hxv : ∀ m : ℕ, ⟪v, (D ^ m) x⟫ = 0) :
    ∃ M : Submodule ℂ H, M ≠ ⊥ ∧ M ≠ ⊤ ∧ IsHyperinvariant T M := by
  obtain ⟨K, hKc, hK0, hcomm⟩ := separated_witness b lam hlam D hD u v hu hv T hT Ω₁ Ω₂ hΩ₁ hΩ₂
    hdisj hc₁ hc₂ x y hx0 hy0 hxS hyR hyu hxv
  exact kim_pearcy_shields T K hKc hK0 (not_scalar b lam D hD u v hu hv T hT) x y hcomm

end MathFormal.Subspace.Pearcy
