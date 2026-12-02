import MathFormal.Subspace.Rank3

/-!
# Injectivity of the contour functional calculus

Let `S` act on a Banach space `X` without eigenvalues, and let `x̂` be a local resolvent of
`x₀ ≠ 0` on `{|z - c| > ρ}`. For `ψ` analytic on `|z - c| < r`, with `ρ < R < r`, the vector

  `ψ[x₀] = -(2πi)⁻¹ ∮_{|w - c| = R} ψ(w) x̂(w) dw`

vanishes only when `ψ ≡ 0`. The proof factors `ψ = P · e` on a closed disc (Mathlib's
`extract_zeros_poles`), approximates `1/e` by its Taylor polynomials, and peels off the linear
factors of `P` using injectivity of `S - a`.
-/

open Filter Topology ContinuousLinearMap Metric Function

namespace MathFormal.Subspace.Pearcy

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

section Inj

variable (S : X →L[ℂ] X) (c : ℂ) (ρ R r : ℝ) (hρ : 0 < ρ) (hR : ρ < R) (hr : R < r)
  (x₀ : X) (xh : ℂ → X) (hxd : DifferentiableOn ℂ xh {z | ρ < ‖z - c‖})
  (hxr : ∀ z, ρ < ‖z - c‖ → S (xh z) - z • xh z = x₀)

theorem fcalc_congr (φ₁ φ₂ : ℂ → ℂ) (hR0 : 0 ≤ R) (h : Set.EqOn φ₁ φ₂ (sphere c R)) :
    fcalc c R xh φ₁ = fcalc c R xh φ₂ := by
  unfold fcalc
  congr 1
  exact circleIntegral.integral_congr hR0 fun w hw => by simp only [h hw]

include hρ hR hxd in
theorem fcalc_sub (φ ψ : ℂ → ℂ) (hφ : ContinuousOn φ (sphere c |R|))
    (hψ : ContinuousOn ψ (sphere c |R|)) :
    fcalc c R xh (fun w => φ w - ψ w) = fcalc c R xh φ - fcalc c R xh ψ := by
  have hfc := fh_continuousOn_sphere c ρ R hρ hR xh hxd
  unfold fcalc
  simp only [sub_smul]
  have i1 : CircleIntegrable (fun w => φ w • xh w) c R := (hφ.smul hfc).circleIntegrable'
  have i2 : CircleIntegrable (fun w => ψ w • xh w) c R := (hψ.smul hfc).circleIntegrable'
  rw [circleIntegral.integral_sub i1 i2, smul_sub]

include hρ hR hxd in
/-- The calculus is bounded in the sup norm on the circle. -/
theorem fcalc_norm_le : ∃ M, 0 ≤ M ∧ ∀ (φ : ℂ → ℂ) (B : ℝ), 0 ≤ B →
    (∀ w ∈ sphere c R, ‖φ w‖ ≤ B) → ‖fcalc c R xh φ‖ ≤ M * B := by
  have hR0 : 0 < R := hρ.trans hR
  have hfc := fh_continuousOn_sphere c ρ R hρ hR xh hxd
  rw [abs_of_pos hR0] at hfc
  obtain ⟨Mf, hMf⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn hfc
  have hMf0 : 0 ≤ Mf := by
    have := hMf (c + R) (by simp [abs_of_pos hR0])
    exact (norm_nonneg _).trans this
  refine ⟨R * Mf, by positivity, fun φ B hB hφ => ?_⟩
  unfold fcalc
  have hint : ‖∮ w in C(c, R), φ w • xh w‖ ≤ 2 * Real.pi * R * (B * Mf) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hR0.le fun w hw => ?_
    rw [norm_smul]
    exact mul_le_mul (hφ w hw) (hMf w hw) (norm_nonneg _) hB
  rw [norm_smul, norm_neg, norm_inv]
  have h2pi : ‖(2 * Real.pi * Complex.I)‖ = 2 * Real.pi := by
    simp [Complex.norm_I, abs_of_pos Real.pi_pos]
  rw [h2pi]
  calc (2 * Real.pi)⁻¹ * ‖∮ w in C(c, R), φ w • xh w‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * (B * Mf)) := by gcongr
    _ = R * Mf * B := by field_simp

include hρ hR hr hxd hxr in
/-- `(w - a) φ` corresponds to `S - a`. -/
theorem fcalc_sub_mul (a : ℂ) (φ : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ (ball c r)) :
    fcalc c R xh (fun w => (w - a) * φ w) = (S - a • (1 : X →L[ℂ] X)) (fcalc c R xh φ) := by
  have hR0 : 0 < R := hρ.trans hR
  have hφc : ContinuousOn φ (sphere c |R|) := by
    refine hφ.continuousOn.mono fun z hz => ?_
    rw [mem_sphere, dist_eq_norm, abs_of_pos hR0] at hz
    rw [mem_ball, dist_eq_norm, hz]; exact hr
  have e : (fun w => (w - a) * φ w) = fun w => w * φ w + (-a) * φ w := by
    funext w; ring
  have e1 := fcalc_add c ρ R hρ hR xh hxd (fun w => w * φ w) (fun w => (-a) * φ w)
    (continuousOn_id.mul hφc) (continuousOn_const.mul hφc)
  have e2 := fcalc_smul c R xh (-a) φ
  have e3 := T_fcalc S c ρ R r hρ hR hr x₀ xh hxd hxr φ hφ
  rw [e, e1, e2, ← e3]
  simp [sub_eq_add_neg]

include hρ hR hr hxd hxr in
theorem fcalc_pow_mul (a : ℂ) (k : ℕ) (φ : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ (ball c r)) :
    fcalc c R xh (fun w => (w - a) ^ k * φ w) =
      ((S - a • (1 : X →L[ℂ] X)) ^ k) (fcalc c R xh φ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (fun w => (w - a) ^ (k + 1) * φ w) = fun w => (w - a) * ((w - a) ^ k * φ w) := by
      funext w; ring
    have hd : DifferentiableOn ℂ (fun w => (w - a) ^ k * φ w) (ball c r) :=
      ((differentiableOn_id.sub_const a).pow k).mul hφ
    rw [e, fcalc_sub_mul S c ρ R r hρ hR hr x₀ xh hxd hxr a _ hd, ih, pow_succ',
      ContinuousLinearMap.mul_apply]

theorem injective_sub_pow (hinj : ∀ (a : ℂ) (y : X), S y = a • y → y = 0) (a : ℂ) (k : ℕ) :
    Injective ((S - a • (1 : X →L[ℂ] X)) ^ k) := by
  have h1 : Injective (S - a • (1 : X →L[ℂ] X)) := by
    intro y₁ y₂ hy
    have h0 : S (y₁ - y₂) = a • (y₁ - y₂) := by
      have : S y₁ - a • y₁ = S y₂ - a • y₂ := by simpa using hy
      rw [map_sub, smul_sub]
      linear_combination (norm := module) this
    exact sub_eq_zero.mp (hinj a _ h0)
  induction k with
  | zero => simpa using injective_id
  | succ k ih =>
    rw [pow_succ']
    exact h1.comp ih



include hρ hR hr hxd hxr in
/-- **Taylor step.** If `ψ[x₀] = 0` then `(χψ)[x₀] = 0` for every `χ` analytic on a closed disc of
radius `R₀ > R`. -/
theorem fcalc_mul_eq_zero (R₀ : ℝ) (hR₀ : R < R₀) (χ : ℂ → ℂ)
    (hχ : DifferentiableOn ℂ χ (closedBall c R₀)) (ψ : ℂ → ℂ)
    (hψ : DifferentiableOn ℂ ψ (ball c r)) (h0 : fcalc c R xh ψ = 0) :
    fcalc c R xh (fun w => χ w * ψ w) = 0 := by
  have hR0 : 0 < R := hρ.trans hR
  have hR₀0 : 0 < R₀ := hR0.trans hR₀
  set R₀' : NNReal := ⟨R₀, hR₀0.le⟩
  have hps := hχ.hasFPowerSeriesOnBall (R := R₀') (by exact_mod_cast hR₀0)
  set p := cauchyPowerSeries χ c R₀'
  set r' : NNReal := ⟨(R + R₀) / 2, by positivity⟩
  have hr' : ((r' : NNReal) : ENNReal) < (R₀' : ENNReal) := by
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    show (R + R₀) / 2 < R₀
    linarith
  have htu := hps.tendstoUniformlyOn hr'
  rw [Metric.tendstoUniformlyOn_iff] at htu
  -- sup bound for `ψ` on the circle
  have hψc : ContinuousOn ψ (sphere c |R|) := by
    refine hψ.continuousOn.mono fun z hz => ?_
    rw [mem_sphere, dist_eq_norm, abs_of_pos hR0] at hz
    rw [mem_ball, dist_eq_norm, hz]; exact hr
  have hψc' := hψc
  rw [abs_of_pos hR0] at hψc'
  obtain ⟨Mψ, hMψ⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn hψc'
  have hMψ0 : 0 ≤ Mψ := (norm_nonneg _).trans (hMψ (c + R) (by simp [abs_of_pos hR0]))
  obtain ⟨M, hM0, hM⟩ := fcalc_norm_le c ρ R hρ hR xh hxd
  -- polynomial multiples are annihilated
  have hk : ∀ k : ℕ, fcalc c R xh (fun w => (w - c) ^ k * ψ w) = 0 := by
    intro k
    rw [fcalc_pow_mul S c ρ R r hρ hR hr x₀ xh hxd hxr c k ψ hψ, h0, map_zero]
  have hn : ∀ n : ℕ, fcalc c R xh (fun w => p.partialSum n (w - c) * ψ w) = 0 := by
    intro n
    induction n with
    | zero =>
      have := fcalc_smul c R xh 0 ψ
      simp only [zero_mul, zero_smul] at this
      simpa [FormalMultilinearSeries.partialSum] using this
    | succ n ih =>
      have e : (fun w => p.partialSum (n + 1) (w - c) * ψ w) =
          fun w => p.partialSum n (w - c) * ψ w + p.coeff n * ((w - c) ^ n * ψ w) := by
        funext w
        simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
          FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
        ring
      have hpc : ContinuousOn (fun w => p.partialSum n (w - c)) (sphere c |R|) :=
        ((p.partialSum_continuous n).comp (continuous_id.sub continuous_const)).continuousOn
      have hq : ContinuousOn (fun w => p.coeff n * ((w - c) ^ n * ψ w)) (sphere c |R|) :=
        continuousOn_const.mul (((continuousOn_id.sub continuousOn_const).pow n).mul hψc)
      have e1 := fcalc_add c ρ R hρ hR xh hxd (fun w => p.partialSum n (w - c) * ψ w)
        (fun w => p.coeff n * ((w - c) ^ n * ψ w)) (hpc.mul hψc) hq
      have e2 := fcalc_smul c R xh (p.coeff n) (fun w => (w - c) ^ n * ψ w)
      rw [e, e1, ih, e2, hk, smul_zero, add_zero]
  -- the limit
  have hχc : ContinuousOn χ (sphere c |R|) := by
    refine hχ.continuousOn.mono fun z hz => ?_
    rw [mem_sphere, dist_eq_norm, abs_of_pos hR0] at hz
    rw [mem_closedBall, dist_eq_norm, hz]; exact hR₀.le
  have hsmall : ∀ ε > 0, ‖fcalc c R xh (fun w => χ w * ψ w)‖ ≤ M * (ε * Mψ) := by
    intro ε hε
    obtain ⟨n, hn'⟩ := (htu ε hε).exists
    have hpc : ContinuousOn (fun w => p.partialSum n (w - c) * ψ w) (sphere c |R|) :=
      (((p.partialSum_continuous n).comp (continuous_id.sub continuous_const)).continuousOn).mul
        hψc
    have e := fcalc_sub c ρ R hρ hR xh hxd (fun w => χ w * ψ w)
      (fun w => p.partialSum n (w - c) * ψ w) (hχc.mul hψc) hpc
    rw [hn n, sub_zero] at e
    rw [← e]
    refine hM _ _ (by positivity) fun w hw => ?_
    have hy : w - c ∈ ball (0 : ℂ) r' := by
      rw [mem_sphere, dist_eq_norm] at hw
      rw [mem_ball, dist_zero_right, hw]
      show R < (R + R₀) / 2
      linarith
    have := hn' (w - c) hy
    rw [add_sub_cancel, dist_eq_norm] at this
    rw [show χ w * ψ w - p.partialSum n (w - c) * ψ w = (χ w - p.partialSum n (w - c)) * ψ w
      by ring, norm_mul]
    exact mul_le_mul this.le (hMψ w hw) (norm_nonneg _) hε.le
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  have := hsmall (ε / (M * Mψ + 1)) (by positivity)
  calc _ ≤ M * (ε / (M * Mψ + 1) * Mψ) := this
    _ = ε * (M * Mψ / (M * Mψ + 1)) := by ring
    _ ≤ ε * 1 := by
        gcongr
        rw [div_le_one (by positivity)]; linarith
    _ = ε := mul_one ε



include hρ hR hr hxd hxr in
/-- **Peeling.** A factorized polynomial never lies in the kernel of the calculus. -/
theorem fcalc_factorized_ne_zero (hx₀ : x₀ ≠ 0) (hinj : ∀ (a : ℂ) (y : X), S y = a • y → y = 0) :
    ∀ (s : Finset ℂ) (d : ℂ → ℤ), 0 ≤ d → d.support ⊆ s →
      fcalc c R xh (factorizedRational d) ≠ 0 := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro d _ hs
    have hd : d = 0 := by
      funext u
      by_contra h
      exact absurd (hs (Function.mem_support.mpr h)) (by simp)
    subst hd
    have e : factorizedRational (0 : ℂ → ℤ) = fun _ => 1 := by
      funext w; simp [factorizedRational]
    rw [e, fcalc_one S c ρ R hρ hR x₀ xh hxd hxr]
    exact hx₀
  | insert a s has ih =>
    intro d hd0 hs
    have hfin : d.HasFiniteSupport := (Finset.finite_toSet (insert a s)).subset hs
    have hext := FactorizedRational.extractFactor a hfin
    set d' := Function.update d a 0
    have hd'0 : 0 ≤ d' := by
      intro u
      by_cases h : u = a
      · subst h; simp [d']
      · simp only [d', Function.update_of_ne h]; exact hd0 u
    have hd's : d'.support ⊆ s := by
      intro u hu
      have hua : u ≠ a := by
        intro h; subst h; simp [d'] at hu
      have : u ∈ insert a s := hs (by
        rw [Function.mem_support] at hu ⊢
        simpa [d', Function.update_of_ne hua] using hu)
      exact (Finset.mem_insert.mp this).resolve_left hua
    have hQ : DifferentiableOn ℂ (factorizedRational d') (ball c r) := fun w _ =>
      (FactorizedRational.analyticAt (hd'0 w)).differentiableAt.differentiableWithinAt
    have hk : (0 : ℤ) ≤ d a := hd0 a
    have e : factorizedRational d =
        fun w => (w - a) ^ (d a).toNat * factorizedRational d' w := by
      rw [hext]
      funext w
      simp only [Pi.mul_apply, Pi.pow_apply]
      rw [← zpow_natCast, Int.toNat_of_nonneg hk]
    rw [e, fcalc_pow_mul S c ρ R r hρ hR hr x₀ xh hxd hxr a _ _ hQ]
    intro h0
    apply ih d' hd'0 hd's
    exact injective_sub_pow S hinj a _ (h0.trans (map_zero _).symm)

/-- Equality modulo a codiscrete set becomes equality at interior points of continuity. -/
theorem eq_of_codiscreteWithin {U : Set ℂ} {F G : ℂ → ℂ} (h : F =ᶠ[codiscreteWithin U] G)
    {x : ℂ} (hxU : U ∈ 𝓝 x) (hF : ContinuousAt F x) (hG : ContinuousAt G x) : F x = G x := by
  have h1 : {z | F z = G z} ∪ Uᶜ ∈ 𝓝[≠] x :=
    mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp h x (mem_of_mem_nhds hxU)
  have h2 : U ∈ 𝓝[≠] x := mem_nhdsWithin_of_mem_nhds hxU
  have h3 : ∀ᶠ z in 𝓝[≠] x, F z = G z := by
    filter_upwards [h1, h2] with z hz1 hz2
    rcases hz1 with h | h
    · exact h
    · exact absurd hz2 h
  exact tendsto_nhds_unique (hF.tendsto.mono_left nhdsWithin_le_nhds)
    ((hG.tendsto.mono_left nhdsWithin_le_nhds).congr' (h3.mono fun z hz => hz.symm))

include hρ hR hr hxd hxr in
/-- **Injectivity of the calculus.** -/
theorem fcalc_eq_zero (hx₀ : x₀ ≠ 0) (hinj : ∀ (a : ℂ) (y : X), S y = a • y → y = 0)
    (ψ : ℂ → ℂ) (hψ : DifferentiableOn ℂ ψ (ball c r)) (h0 : fcalc c R xh ψ = 0) :
    ∀ z ∈ ball c r, ψ z = 0 := by
  classical
  have hR0 : 0 < R := hρ.trans hR
  by_contra hne
  push Not at hne
  obtain ⟨z₁, hz₁, hψz₁⟩ := hne
  have hψa : AnalyticOnNhd ℂ ψ (ball c r) := hψ.analyticOnNhd isOpen_ball
  set R₀ := (R + r) / 2
  have hRR₀ : R < R₀ := by simp only [R₀]; linarith
  set U := closedBall c R₀
  have hU : U ⊆ ball c r := closedBall_subset_ball (by simp only [R₀]; linarith)
  have hψU : AnalyticOnNhd ℂ ψ U := hψa.mono hU
  have h₁ : MeromorphicOn ψ U := hψU.meromorphicOn
  have h₂ : ∀ u : U, meromorphicOrderAt ψ u ≠ ⊤ := by
    intro u hu
    rw [meromorphicOrderAt_eq_top_iff] at hu
    have hev : ∀ᶠ z in 𝓝 (u : ℂ), ψ z = 0 :=
      (hψU u u.2).frequently_zero_iff_eventually_zero.mp hu.frequently
    have := hψa.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball c r).isPreconnected
      (hU u.2) hev
    exact hψz₁ (this hz₁)
  have h₃ : (MeromorphicOn.divisor ψ U).support.Finite :=
    (MeromorphicOn.divisor ψ U).finiteSupport (isCompact_closedBall c R₀)
  obtain ⟨g, hga, hgne, heq⟩ := h₁.extract_zeros_poles h₂ h₃
  set d : ℂ → ℤ := ⇑(MeromorphicOn.divisor ψ U)
  have hd0 : 0 ≤ d := fun x => by simpa using (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hψU) x
  -- `1/g` is analytic on the closed disc
  have hginv : DifferentiableOn ℂ (fun w => (g w)⁻¹) U :=
    hga.differentiableOn.inv fun w hw => hgne ⟨w, hw⟩
  have hmul := fcalc_mul_eq_zero S c ρ R r hρ hR hr x₀ xh hxd hxr R₀ hRR₀ _ hginv ψ hψ h0
  -- on the circle, `ψ / g` is the polynomial
  have hcongr : Set.EqOn (fun w => (g w)⁻¹ * ψ w) (factorizedRational d) (sphere c R) := by
    intro w hw
    have hwU : U ∈ 𝓝 w := by
      refine closedBall_mem_nhds_of_mem ?_
      rw [mem_ball, dist_eq_norm]
      rw [mem_sphere, dist_eq_norm] at hw
      rw [hw]; exact hRR₀
    have hwU' : w ∈ U := mem_of_mem_nhds hwU
    have e := eq_of_codiscreteWithin heq hwU
      (hψU w hwU').continuousAt
      (((FactorizedRational.analyticAt (hd0 w)).smul (hga w hwU')).continuousAt)
    simp only [smul_eq_mul, Pi.mul_apply] at e
    show (g w)⁻¹ * ψ w = factorizedRational d w
    rw [e]
    field_simp [hgne ⟨w, hwU'⟩]
  have hP : fcalc c R xh (factorizedRational d) = 0 := by
    rw [← fcalc_congr c R xh _ _ hR0.le hcongr]; exact hmul
  exact fcalc_factorized_ne_zero S c ρ R r hρ hR hr x₀ xh hxd hxr hx₀ hinj h₃.toFinset d hd0
    (fun u hu => h₃.mem_toFinset.mpr hu) hP

end Inj

end MathFormal.Subspace.Pearcy
