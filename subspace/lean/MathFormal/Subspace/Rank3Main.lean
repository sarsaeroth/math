import MathFormal.Subspace.FCalc

/-!
# Theorem 6.3, continued: `K u ∉ ℂ f`, the dual statements, and `rank [D, K] = 3`
-/

open Filter Topology ContinuousLinearMap Metric Function
open scoped InnerProduct

set_option synthInstance.maxHeartbeats 400000

namespace MathFormal.Subspace.Pearcy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "⟪" a ", " b "⟫" => @inner ℂ _ _ a b

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- The exterior of a closed disc is preconnected. -/
theorem isPreconnected_exterior (c : ℂ) (ρ : ℝ) : IsPreconnected {z : ℂ | ρ < ‖z - c‖} := by
  by_cases hρ : ρ < 0
  · have : {z : ℂ | ρ < ‖z - c‖} = Set.univ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      linarith [norm_nonneg (z - c)]
    rw [this]; exact isPreconnected_univ
  push Not at hρ
  have himg : {z : ℂ | ρ < ‖z - c‖} =
      (fun p : ℝ × ℝ => circleMap c p.1 p.2) '' (Set.Ioi ρ ×ˢ Set.univ) := by
    ext z
    constructor
    · intro hz
      refine ⟨(‖z - c‖, Complex.arg (z - c)), ⟨hz, Set.mem_univ _⟩, ?_⟩
      simp only [circleMap]
      rw [Complex.norm_mul_exp_arg_mul_I]
      ring
    · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
      simp only [Set.mem_Ioi] at ht
      show ρ < ‖circleMap c t θ - c‖
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by linarith)]
      exact ht
  rw [himg]
  refine (isPreconnected_Ioi.prod isPreconnected_univ).image _ ?_
  refine Continuous.continuousOn ?_
  unfold circleMap
  fun_prop

/-- A complex number bounded by `C / (t - A)` for all large `t` vanishes. -/
theorem eq_zero_of_norm_le_div (κ : ℂ) (C A M : ℝ)
    (h : ∀ t : ℝ, M < t → A < t → ‖κ‖ ≤ C / (t - A)) : κ = 0 := by
  by_contra hκ
  have hk : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  have hC : 0 < C := by
    have h0 := h (max M A + 1) (by linarith [le_max_left M A]) (by linarith [le_max_right M A])
    have hpos : 0 < max M A + 1 - A := by linarith [le_max_right M A]
    rw [le_div_iff₀ hpos] at h0
    nlinarith
  set t := max M A + 1 + 2 * C / ‖κ‖
  have h2 : 0 ≤ 2 * C / ‖κ‖ := by positivity
  have h1 := h t (by simp only [t]; linarith [le_max_left M A])
    (by simp only [t]; linarith [le_max_right M A])
  have hpos : 0 < t - A := by simp only [t]; linarith [le_max_right M A]
  rw [le_div_iff₀ hpos] at h1
  have : ‖κ‖ * (t - A) ≥ ‖κ‖ * (1 + 2 * C / ‖κ‖) := by
    apply mul_le_mul_of_nonneg_left _ hk.le
    simp only [t]; linarith [le_max_right M A]
  have e : ‖κ‖ * (1 + 2 * C / ‖κ‖) = ‖κ‖ + 2 * C := by field_simp
  linarith

/-- **Decay at infinity.** If a functional is constant on a local resolvent near `∞`, the constant
is zero and the functional annihilates every `S^m x₀`. -/
theorem resolvent_decay (S : X →L[ℂ] X) (c : ℂ) (ρ : ℝ) (x₀ : X) (xh : ℂ → X)
    (hxr : ∀ z, ρ < ‖z - c‖ → S (xh z) - z • xh z = x₀) (ℓ : X →L[ℂ] ℂ) (κ : ℂ) (M : ℝ)
    (hℓ : ∀ z : ℂ, M < ‖z‖ → ℓ (xh z) = κ) : κ = 0 ∧ ∀ m : ℕ, ℓ ((S ^ m) x₀) = 0 := by
  set M' := max M (‖c‖ + |ρ| + ‖S‖)
  have hM' : ‖c‖ + |ρ| + ‖S‖ ≤ M' := le_max_right _ _
  have hU : ∀ t : ℝ, M' < t →
      ρ < ‖(t : ℂ) - c‖ ∧ ‖S‖ < ‖(t : ℂ)‖ ∧ M < ‖(t : ℂ)‖ ∧ ‖(t : ℂ)‖ = t := by
    intro t ht
    have ht0 : 0 < t := by
      linarith [norm_nonneg c, abs_nonneg ρ, norm_nonneg S]
    have hn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    refine ⟨?_, ?_, ?_, hn⟩
    · have := norm_sub_norm_le (t : ℂ) c
      rw [hn] at this
      linarith [le_abs_self ρ, norm_nonneg S]
    · rw [hn]; linarith [norm_nonneg c, abs_nonneg ρ]
    · rw [hn]; linarith [le_max_left M (‖c‖ + |ρ| + ‖S‖)]
  have hbd : ∀ t : ℝ, M' < t → ‖xh t‖ ≤ ‖x₀‖ / (t - ‖S‖) := by
    intro t ht
    obtain ⟨h1, h2, -, hn⟩ := hU t ht
    have := norm_local_resolvent_le S x₀ (xh t) t (hxr _ h1) h2
    rwa [hn] at this
  have hsmall : ∀ (y : ℂ) (L : X →L[ℂ] ℂ), (∀ t : ℝ, M' < t → L (xh t) = y) → y = 0 := by
    intro y L hL
    refine eq_zero_of_norm_le_div y (‖L‖ * ‖x₀‖) ‖S‖ M' fun t ht hA => ?_
    rw [← hL t ht]
    calc ‖L (xh t)‖ ≤ ‖L‖ * ‖xh t‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (‖x₀‖ / (t - ‖S‖)) := by gcongr; exact hbd t ht
      _ = ‖L‖ * ‖x₀‖ / (t - ‖S‖) := by ring
  have hκ : κ = 0 := hsmall κ ℓ fun t ht => hℓ t (hU t ht).2.2.1
  -- induction
  have key : ∀ m : ℕ, (∀ t : ℝ, M' < t → ℓ ((S ^ m) (xh t)) = 0) →
      ℓ ((S ^ m) x₀) = 0 ∧ ∀ t : ℝ, M' < t → ℓ ((S ^ (m + 1)) (xh t)) = 0 := by
    intro m hm
    have hrel : ∀ t : ℝ, M' < t → ℓ ((S ^ (m + 1)) (xh t)) = ℓ ((S ^ m) x₀) := by
      intro t ht
      have e : S (xh t) = x₀ + (t : ℂ) • xh t := by
        rw [← hxr _ (hU t ht).1]; abel
      rw [pow_succ, ContinuousLinearMap.mul_apply, e, map_add, map_smul, map_add, map_smul,
        hm t ht, smul_zero, add_zero]
    have h0 : ℓ ((S ^ m) x₀) = 0 := hsmall _ (ℓ.comp (S ^ (m + 1))) fun t ht => hrel t ht
    exact ⟨h0, fun t ht => (hrel t ht).trans h0⟩
  have hall : ∀ m : ℕ, ∀ t : ℝ, M' < t → ℓ ((S ^ m) (xh t)) = 0 := by
    intro m
    induction m with
    | zero => intro t ht; simpa [hκ] using hℓ t (hU t ht).2.2.1
    | succ m ih => exact (key m ih).2
  exact ⟨hκ, fun m => (key m (hall m)).1⟩

/-- Precomposition with `T`, acting on functionals. -/
noncomputable def precomp (T : H →L[ℂ] H) : (H →L[ℂ] ℂ) →L[ℂ] (H →L[ℂ] ℂ) :=
  (ContinuousLinearMap.compL ℂ H H ℂ).flip T

theorem precomp_apply (T : H →L[ℂ] H) (Λ : H →L[ℂ] ℂ) (h : H) :
    precomp T Λ h = Λ (T h) := rfl

theorem precomp_pow_apply (T : H →L[ℂ] H) (m : ℕ) (Λ : H →L[ℂ] ℂ) (h : H) :
    ((precomp T) ^ m) Λ h = Λ ((T ^ m) h) := by
  induction m generalizing h with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, precomp_apply, ih, pow_succ,
      ContinuousLinearMap.mul_apply]

section Main

variable (T : H →L[ℂ] H) (c₁ c₂ : ℂ) (ρ₁ ρ₂ R : ℝ) (hρ₁ : 0 < ρ₁) (hR : ρ₁ < R)
  (hsep : R + ρ₂ < ‖c₁ - c₂‖)
  (f g : H) (fh : ℂ → H) (hfd : DifferentiableOn ℂ fh {z | ρ₁ < ‖z - c₁‖})
  (hfr : ∀ z, ρ₁ < ‖z - c₁‖ → T (fh z) - z • fh z = f)
  (γ : ℂ → H →L[ℂ] ℂ) (hγd : DifferentiableOn ℂ γ {z | ρ₂ < ‖z - c₂‖})
  (hγr : ∀ z, ρ₂ < ‖z - c₂‖ → ∀ h, γ z (T h) - z * γ z h = ⟪g, h⟫)

include hγr in
theorem gamma_resolvent : ∀ z, ρ₂ < ‖z - c₂‖ → precomp T (γ z) - z • γ z = innerSL ℂ g := by
  intro z hz
  ext h
  simp only [sub_apply, precomp_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
  exact hγr z hz h

include hρ₁ hR hsep hfd hfr hγd hγr in
/-- **Step 2.** If `u` is cyclic for `T`, `f, g ≠ 0` and `T` has no eigenvalues, then `K u ∉ ℂ f`. -/
theorem step2 (hinj : ∀ (a : ℂ) (y : H), T y = a • y → y = 0) (u : H)
    (hcu : ∀ z : H, (∀ m : ℕ, ⟪z, (T ^ m) u⟫ = 0) → z = 0) (hg0 : g ≠ 0) (hf0 : f ≠ 0)
    (α : ℂ) : contourK c₁ R fh γ u ≠ α • f := by
  intro hq
  have hR0 : 0 < R := hρ₁.trans hR
  set r₂ := ‖c₁ - c₂‖ - ρ₂
  have hRr₂ : R < r₂ := by simp only [r₂]; linarith
  have hball := ball_sub_U₂ c₁ c₂ ρ₂ R hsep
  have hγc : ContinuousOn γ (sphere c₁ |R|) := by
    refine hγd.continuousOn.mono fun z hz => hball z ?_
    rw [mem_sphere, dist_eq_norm, abs_of_pos hR0] at hz
    rw [mem_ball, dist_eq_norm, hz]; exact hRr₂
  set U₂ := {z : ℂ | ρ₂ < ‖z - c₂‖}
  have hU₂o : IsOpen U₂ := isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have hγu : DifferentiableOn ℂ (fun w => γ w u) U₂ :=
    (ContinuousLinearMap.apply ℂ ℂ u).differentiable.comp_differentiableOn hγd
  have hcd : DifferentiableOn ℂ (fun w => γ w u) (ball c₁ r₂) :=
    hγu.mono fun w hw => hball w hw
  have hsph : ContinuousOn (fun w => γ w u) (sphere c₁ |R|) := by
    refine hcd.continuousOn.mono fun z hz => ?_
    rw [mem_sphere, dist_eq_norm, abs_of_pos hR0] at hz
    rw [mem_ball, dist_eq_norm, hz]; exact hRr₂
  set ψ : ℂ → ℂ := fun w => γ w u + α * 1
  have hψd : DifferentiableOn ℂ ψ (ball c₁ r₂) := hcd.add (differentiableOn_const _)
  have hfc0 : fcalc c₁ R fh ψ = 0 := by
    have e1 := fcalc_add c₁ ρ₁ R hρ₁ hR fh hfd (fun w => γ w u) (fun _ => α * 1) hsph
      continuousOn_const
    have e2 := fcalc_smul c₁ R fh α (fun _ => 1)
    have e3 := fcalc_one T c₁ ρ₁ R hρ₁ hR f fh hfd hfr
    have e4 := contourK_apply c₁ ρ₁ R hρ₁ hR fh hfd γ hγc u
    rw [hq] at e4
    have e5 : fcalc c₁ R fh (fun w => γ w u) = -(α • f) := by rw [e4, neg_neg]
    rw [e1, e2, e3, e5, neg_add_cancel]
  have hz := fcalc_eq_zero T c₁ ρ₁ R r₂ hρ₁ hR hRr₂ f fh hfd hfr hf0 hinj ψ hψd hfc0
  have hψa : AnalyticOnNhd ℂ ψ U₂ := (hγu.add (differentiableOn_const _)).analyticOnNhd hU₂o
  have hc₁ : c₁ ∈ U₂ := hball c₁ (mem_ball_self (by linarith))
  have hev : ψ =ᶠ[𝓝 c₁] 0 :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (by linarith))) hz
  have hall := hψa.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_exterior c₂ ρ₂) hc₁ hev
  have hγα : ∀ z : ℂ, ‖c₂‖ + |ρ₂| < ‖z‖ → (ContinuousLinearMap.apply ℂ ℂ u) (γ z) = -α := by
    intro z hz'
    have hzU : z ∈ U₂ := by
      show ρ₂ < ‖z - c₂‖
      have := norm_sub_norm_le z c₂
      linarith [le_abs_self ρ₂]
    have := hall hzU
    simp only [ψ, Pi.zero_apply, mul_one] at this
    simp only [ContinuousLinearMap.apply_apply]
    linear_combination this
  obtain ⟨-, hmom⟩ := resolvent_decay (precomp T) c₂ ρ₂ (innerSL ℂ g) γ
    (gamma_resolvent T c₂ ρ₂ g γ hγr) (ContinuousLinearMap.apply ℂ ℂ u) (-α) _ hγα
  apply hg0
  apply hcu
  intro m
  have := hmom m
  rwa [ContinuousLinearMap.apply_apply, precomp_pow_apply, innerSL_apply_apply] at this

end Main

end MathFormal.Subspace.Pearcy
