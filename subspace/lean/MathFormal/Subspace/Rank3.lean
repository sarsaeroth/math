import MathFormal.Subspace.Contour
import MathFormal.Subspace.Separated

/-!
# Theorem 6.3: the contour witness has `rank [D, K] = 3` (disc version)

Notation: `U₁ = {|z - c₁| > ρ₁}` carries the local resolvent `f̂` of `f`, and
`U₂ = {|z - c₂| > ρ₂}` carries the dual local resolvent `γ` of `g`. The two closed discs are disjoint,
and `K` is the contour witness on the circle `|z - c₁| = R`, with `ρ₁ < R` and
`R + ρ₂ < |c₁ - c₂|`.
-/

open Filter Topology ContinuousLinearMap Metric
open scoped InnerProduct

namespace MathFormal.Subspace.Pearcy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "⟪" a ", " b "⟫" => @inner ℂ _ _ a b

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- A bound for a local resolvent far out. -/
theorem norm_local_resolvent_le (T : X →L[ℂ] X) (f x : X) (z : ℂ)
    (hz : T x - z • x = f) (hzT : ‖T‖ < ‖z‖) : ‖x‖ ≤ ‖f‖ / (‖z‖ - ‖T‖) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : z • x = T x - f := by rw [← hz]; abel
  have h2 : ‖z‖ * ‖x‖ ≤ ‖T‖ * ‖x‖ + ‖f‖ := by
    rw [← norm_smul, h1]
    calc ‖T x - f‖ ≤ ‖T x‖ + ‖f‖ := norm_sub_le _ _
      _ ≤ ‖T‖ * ‖x‖ + ‖f‖ := by gcongr; exact T.le_opNorm _
  linarith

/-- **Gluing.** `⟪g, f̂(w)⟫ = 0` on `U₁` and `γ(z)(f) = 0` on `U₂`, provided the closed discs are
disjoint. -/
theorem glue_zero (T : H →L[ℂ] H) (c₁ c₂ : ℂ) (ρ₁ ρ₂ : ℝ) (hdisj : ρ₁ + ρ₂ < ‖c₁ - c₂‖)
    (f g : H) (fh : ℂ → H) (hfd : DifferentiableOn ℂ fh {z | ρ₁ < ‖z - c₁‖})
    (hfr : ∀ z, ρ₁ < ‖z - c₁‖ → T (fh z) - z • fh z = f)
    (γ : ℂ → H →L[ℂ] ℂ) (hγd : DifferentiableOn ℂ γ {z | ρ₂ < ‖z - c₂‖})
    (hγr : ∀ z, ρ₂ < ‖z - c₂‖ → ∀ h, γ z (T h) - z * γ z h = ⟪g, h⟫) :
    (∀ w, ρ₁ < ‖w - c₁‖ → ⟪g, fh w⟫ = 0) ∧ (∀ z, ρ₂ < ‖z - c₂‖ → γ z f = 0) := by
  classical
  set U₁ := {z : ℂ | ρ₁ < ‖z - c₁‖}
  set U₂ := {z : ℂ | ρ₂ < ‖z - c₂‖}
  have hU₁ : IsOpen U₁ := isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have hU₂ : IsOpen U₂ := isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have hcover : ∀ z, z ∈ U₁ ∨ z ∈ U₂ := by
    intro z
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    simp only [U₁, U₂, Set.mem_setOf_eq, not_lt] at h1 h2
    have := norm_sub_le (z - c₂) (z - c₁)
    rw [show z - c₂ - (z - c₁) = c₁ - c₂ by ring] at this
    linarith
  -- agreement on the overlap
  have hagree : ∀ z ∈ U₁, z ∈ U₂ → γ z f = ⟪g, fh z⟫ := by
    intro z hz1 hz2
    have := hγr z hz2 (fh z)
    rw [← hfr z hz1, map_sub, map_smul, smul_eq_mul]
    exact this
  -- the glued function
  let G : ℂ → ℂ := fun z => if z ∈ U₁ then ⟪g, fh z⟫ else γ z f
  have hG1 : ∀ z ∈ U₁, G z = ⟪g, fh z⟫ := fun z hz => if_pos hz
  have hG2 : ∀ z ∈ U₂, G z = γ z f := by
    intro z hz
    by_cases h : z ∈ U₁
    · rw [hG1 z h, hagree z h hz]
    · exact if_neg h
  have hGd : Differentiable ℂ G := by
    intro z
    rcases hcover z with h | h
    · have hd : DifferentiableAt ℂ (fun w => ⟪g, fh w⟫) z :=
        ((innerSL ℂ g).differentiableAt).comp z (hfd.differentiableAt (hU₁.mem_nhds h))
      exact hd.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU₁.mem_nhds h) fun w hw => hG1 w hw)
    · have hd : DifferentiableAt ℂ (fun w => γ w f) z :=
        ((ContinuousLinearMap.apply ℂ ℂ f).differentiableAt).comp z
          (hγd.differentiableAt (hU₂.mem_nhds h))
      exact hd.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU₂.mem_nhds h) fun w hw => hG2 w hw)
  -- decay at infinity
  have hGt : Tendsto G (cocompact ℂ) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set M := ‖T‖ + ‖c₁‖ + |ρ₁| + 1 + 2 * ‖g‖ * ‖f‖ / ε
    rw [Filter.Eventually, Metric.mem_cocompact_iff_closedBall_compl_subset (0 : ℂ)]
    refine ⟨M, fun z hz => ?_⟩
    simp only [Set.mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hz
    have hgf0 : 0 ≤ 2 * ‖g‖ * ‖f‖ / ε := by positivity
    have hzT : ‖T‖ < ‖z‖ := by
      have := abs_nonneg ρ₁; have := norm_nonneg c₁; linarith
    have hz1 : z ∈ U₁ := by
      show ρ₁ < ‖z - c₁‖
      have := norm_sub_norm_le z c₁
      have := le_abs_self ρ₁
      linarith [norm_nonneg T]
    show dist (G z) 0 < ε
    rw [hG1 z hz1, dist_zero_right]
    have hb := norm_local_resolvent_le T f (fh z) z (hfr z hz1) hzT
    have hgap : 2 * ‖g‖ * ‖f‖ / ε < ‖z‖ - ‖T‖ := by
      have := abs_nonneg ρ₁; have := norm_nonneg c₁; linarith
    calc ‖⟪g, fh z⟫‖ ≤ ‖g‖ * ‖fh z‖ := norm_inner_le_norm _ _
      _ ≤ ‖g‖ * (‖f‖ / (‖z‖ - ‖T‖)) := by gcongr
      _ < ε := by
          by_cases hgf : ‖g‖ * ‖f‖ = 0
          · rw [← mul_div_assoc, hgf, zero_div]; exact hε
          · have hpos : 0 < ‖g‖ * ‖f‖ := lt_of_le_of_ne (by positivity) (Ne.symm hgf)
            rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
            have : 2 * ‖g‖ * ‖f‖ < ε * (‖z‖ - ‖T‖) := by
              rw [div_lt_iff₀ hε] at hgap; linarith
            nlinarith
  have hzero : ∀ z, G z = 0 := fun z => hGd.apply_eq_of_tendsto_cocompact z hGt
  exact ⟨fun w hw => by rw [← hG1 w hw]; exact hzero w,
    fun z hz => by rw [← hG2 z hz]; exact hzero z⟩


/-- The contour functional calculus `φ[f] = -(2πi)⁻¹ ∮ φ(w) f̂(w) dw` on `|w - c| = R`. -/
noncomputable def fcalc (c : ℂ) (R : ℝ) (fh : ℂ → X) (φ : ℂ → ℂ) : X :=
  -(2 * Real.pi * Complex.I)⁻¹ • ∮ w in C(c, R), φ w • fh w

section Calculus

variable (T : X →L[ℂ] X) (c : ℂ) (r₁ R r₂ : ℝ) (hr₁ : 0 < r₁) (h1 : r₁ < R) (h2 : R < r₂)
  (f : X) (fh : ℂ → X) (hfd : DifferentiableOn ℂ fh {z | r₁ < ‖z - c‖})
  (hfr : ∀ z, r₁ < ‖z - c‖ → T (fh z) - z • fh z = f)

include hr₁ h1 hfd in
theorem fh_continuousOn_sphere : ContinuousOn fh (sphere c |R|) := by
  have hR : 0 < R := hr₁.trans h1
  intro z hz
  rw [mem_sphere, dist_eq_norm, abs_of_pos hR] at hz
  have : r₁ < ‖z - c‖ := by rw [hz]; exact h1
  exact (hfd.differentiableAt (isOpen_lt continuous_const
    (continuous_id.sub continuous_const).norm |>.mem_nhds this)).continuousAt.continuousWithinAt

include hr₁ h1 hfd hfr in
theorem fcalc_one : fcalc c R fh (fun _ => 1) = f := by
  unfold fcalc
  simp only [one_smul]
  rw [circleIntegral_local_resolvent T c r₁ R hr₁ h1 f fh hfd hfr, smul_smul]
  have h2pi : (2 * Real.pi * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hc : (-(2 * Real.pi * Complex.I)⁻¹ * -(2 * Real.pi * Complex.I)) = 1 := by
    rw [neg_mul_neg, inv_mul_cancel₀ h2pi]
  rw [hc, one_smul]

include hr₁ h1 hfd in
theorem fcalc_add (φ ψ : ℂ → ℂ) (hφ : ContinuousOn φ (sphere c |R|))
    (hψ : ContinuousOn ψ (sphere c |R|)) :
    fcalc c R fh (fun w => φ w + ψ w) = fcalc c R fh φ + fcalc c R fh ψ := by
  have hfc := fh_continuousOn_sphere c r₁ R hr₁ h1 fh hfd
  unfold fcalc
  simp only [add_smul]
  have i1 : CircleIntegrable (fun w => φ w • fh w) c R := (hφ.smul hfc).circleIntegrable'
  have i2 : CircleIntegrable (fun w => ψ w • fh w) c R := (hψ.smul hfc).circleIntegrable'
  rw [circleIntegral.integral_add i1 i2, smul_add]

theorem fcalc_smul (a : ℂ) (φ : ℂ → ℂ) :
    fcalc c R fh (fun w => a * φ w) = a • fcalc c R fh φ := by
  unfold fcalc
  simp only [mul_smul]
  rw [circleIntegral.integral_smul, smul_comm]

include hr₁ h1 hfd hfr h2 in
/-- `T (φ[f]) = (w φ)[f]` for `φ` analytic on `|w - c| < r₂`. -/
theorem T_fcalc (φ : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ (ball c r₂)) :
    T (fcalc c R fh φ) = fcalc c R fh (fun w => w * φ w) := by
  have hR : 0 < R := hr₁.trans h1
  have hfc := fh_continuousOn_sphere c r₁ R hr₁ h1 fh hfd
  have hφc : ContinuousOn φ (sphere c |R|) := by
    refine hφ.continuousOn.mono fun z hz => ?_
    rw [mem_sphere, dist_eq_norm, abs_of_pos hR] at hz
    rw [mem_ball, dist_eq_norm, hz]; exact h2
  unfold fcalc
  have i0 : CircleIntegrable (fun w => φ w • fh w) c R := (hφc.smul hfc).circleIntegrable'
  rw [map_smul, clm_circleIntegral T (fun w => φ w • fh w) c R i0]
  congr 1
  -- `T (φ f̂) = φ f + w φ f̂`
  have hpt : Set.EqOn (fun w => T (φ w • fh w)) (fun w => φ w • f + (w * φ w) • fh w)
      (sphere c R) := by
    intro w hw
    have hw' : r₁ < ‖w - c‖ := by
      rw [mem_sphere, dist_eq_norm] at hw; rw [hw]; exact h1
    show T (φ w • fh w) = φ w • f + (w * φ w) • fh w
    rw [map_smul, show T (fh w) = f + w • fh w by rw [← hfr w hw']; abel, smul_add, mul_smul,
      smul_comm (φ w) w]
  rw [circleIntegral.integral_congr hR.le hpt]
  have hint1 : CircleIntegrable (fun w => φ w • f) c R := (hφc.smul continuousOn_const).circleIntegrable'
  have hint2 : CircleIntegrable (fun w => (w * φ w) • fh w) c R :=
    ((continuousOn_id.mul hφc).smul hfc).circleIntegrable'
  rw [circleIntegral.integral_add hint1 hint2, circleIntegral.integral_smul_const]
  -- `∮ φ = 0` by Cauchy's theorem
  have hzero : (∮ w in C(c, R), φ w) = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le
      Set.countable_empty ?_ ?_
    · refine hφ.continuousOn.mono fun z hz => ?_
      rw [mem_closedBall] at hz; rw [mem_ball]; linarith
    · intro z hz
      refine hφ.differentiableAt (isOpen_ball.mem_nhds ?_)
      have := hz.1; rw [mem_ball] at this ⊢; linarith
  rw [hzero, zero_smul, zero_add]

end Calculus


/-- The contour witness operator. -/
noncomputable def contourK (c : ℂ) (R : ℝ) (fh : ℂ → H) (γ : ℂ → H →L[ℂ] ℂ) : H →L[ℂ] H :=
  (2 * Real.pi * Complex.I)⁻¹ • ∮ z in C(c, R), (γ z).smulRight (fh z)

section Main

variable (T : H →L[ℂ] H) (c₁ c₂ : ℂ) (ρ₁ ρ₂ R : ℝ) (hρ₁ : 0 < ρ₁) (hR : ρ₁ < R)
  (hsep : R + ρ₂ < ‖c₁ - c₂‖)
  (f g : H) (fh : ℂ → H) (hfd : DifferentiableOn ℂ fh {z | ρ₁ < ‖z - c₁‖})
  (hfr : ∀ z, ρ₁ < ‖z - c₁‖ → T (fh z) - z • fh z = f)
  (γ : ℂ → H →L[ℂ] ℂ) (hγd : DifferentiableOn ℂ γ {z | ρ₂ < ‖z - c₂‖})
  (hγr : ∀ z, ρ₂ < ‖z - c₂‖ → ∀ h, γ z (T h) - z * γ z h = ⟪g, h⟫)

include hsep in
/-- The disc `|z - c₁| < ‖c₁ - c₂‖ - ρ₂` lies in `U₂`. -/
theorem ball_sub_U₂ : ∀ z ∈ ball c₁ (‖c₁ - c₂‖ - ρ₂), ρ₂ < ‖z - c₂‖ := by
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  have := norm_sub_le (z - c₂) (z - c₁)
  rw [show z - c₂ - (z - c₁) = c₁ - c₂ by ring] at this
  linarith

include hρ₁ hR hfd in
/-- Evaluation of the contour operator. -/
theorem contourK_apply (hγc : ContinuousOn γ (sphere c₁ |R|)) (h : H) :
    contourK c₁ R fh γ h = -fcalc c₁ R fh (fun w => γ w h) := by
  have hR0 : 0 < R := hρ₁.trans hR
  have hfc := fh_continuousOn_sphere c₁ ρ₁ R hρ₁ hR fh hfd
  have hΦeq : ∀ z, (γ z).smulRight (fh z) = StrongDual.smulRightL ℂ H H (γ z) (fh z) := by
    intro z; ext x; simp
  have hΦc : ContinuousOn (fun z => (γ z).smulRight (fh z)) (sphere c₁ |R|) := by
    have h2 : Continuous (fun p : (H →L[ℂ] ℂ) × H => StrongDual.smulRightL ℂ H H p.1 p.2) :=
      (StrongDual.smulRightL ℂ H H).continuous₂
    exact (h2.comp_continuousOn (hγc.prodMk hfc)).congr fun z _ => hΦeq z
  have hev := clm_circleIntegral (ContinuousLinearMap.apply ℂ H h)
    (fun z => (γ z).smulRight (fh z)) c₁ R hΦc.circleIntegrable'
  simp only [ContinuousLinearMap.apply_apply] at hev
  unfold contourK fcalc
  rw [smul_apply, hev, neg_smul, neg_neg]
  simp

include hρ₁ hR hsep hfd hfr hγd hγr in
/-- `γ(z)` annihilates the whole functional calculus, for `z ∈ U₂` off the circle. -/
theorem gamma_fcalc_zero (z : ℂ) (hz : ρ₂ < ‖z - c₂‖) (hzR : ‖z - c₁‖ ≠ R) (φ : ℂ → ℂ)
    (hφ : ContinuousOn φ (sphere c₁ |R|)) : γ z (fcalc c₁ R fh φ) = 0 := by
  have hR0 : 0 < R := hρ₁.trans hR
  have hfc := fh_continuousOn_sphere c₁ ρ₁ R hρ₁ hR fh hfd
  obtain ⟨hg1, hg2⟩ := glue_zero T c₁ c₂ ρ₁ ρ₂ (by linarith) f g fh hfd hfr γ hγd hγr
  have hpt : Set.EqOn (fun w => γ z (φ w • fh w)) (fun _ => (0 : ℂ)) (sphere c₁ R) := by
    intro w hw
    rw [mem_sphere, dist_eq_norm] at hw
    have hw1 : ρ₁ < ‖w - c₁‖ := by rw [hw]; exact hR
    have hwz : w - z ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; rw [← h, hw] at hzR; exact hzR rfl
    have e1 := hγr z hz (fh w)
    rw [show T (fh w) = f + w • fh w by rw [← hfr w hw1]; abel, map_add, map_smul,
      hg2 z hz, hg1 w hw1, smul_eq_mul, zero_add] at e1
    have e2 : (w - z) * γ z (fh w) = 0 := by rw [sub_mul]; exact e1
    show γ z (φ w • fh w) = 0
    rw [map_smul, (mul_eq_zero.mp e2).resolve_left hwz, smul_zero]
  have i0 : CircleIntegrable (fun w => φ w • fh w) c₁ R := (hφ.smul hfc).circleIntegrable'
  unfold fcalc
  rw [map_smul, clm_circleIntegral (γ z) (fun w => φ w • fh w) c₁ R i0,
    circleIntegral.integral_congr hR0.le hpt]
  have h0 : (∮ w in C(c₁, R), (0 : ℂ)) = 0 := by simp [circleIntegral]
  rw [h0, smul_zero]

include hρ₁ hR hsep hfd hfr hγd hγr in
/-- **Step 1.** If `u` is cyclic for `T` and `g ≠ 0`, then `u ∉ span {f, K u}`. -/
theorem step1 (u : H) (hcu : ∀ z : H, (∀ m : ℕ, ⟪z, (T ^ m) u⟫ = 0) → z = 0) (hg0 : g ≠ 0) :
    u ∉ Submodule.span ℂ ({f, contourK c₁ R fh γ u} : Set H) := by
  intro hmem
  have hR0 : 0 < R := hρ₁.trans hR
  set r₂ := ‖c₁ - c₂‖ - ρ₂
  have hRr₂ : R < r₂ := by simp only [r₂]; linarith
  have hball := ball_sub_U₂ c₁ c₂ ρ₂ R hsep
  have hγc : ContinuousOn γ (sphere c₁ |R|) := by
    refine hγd.continuousOn.mono fun z hz => hball z ?_
    rw [mem_sphere, dist_eq_norm, abs_of_pos hR0] at hz
    rw [mem_ball, dist_eq_norm, hz]; exact hRr₂
  have hcd : DifferentiableOn ℂ (fun w => γ w u) (ball c₁ r₂) := fun w hw =>
    ((ContinuousLinearMap.apply ℂ ℂ u).differentiableAt.comp w
      (hγd.differentiableAt ((isOpen_lt continuous_const
        (continuous_id.sub continuous_const).norm).mem_nhds (hball w hw)))).differentiableWithinAt
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
  -- `u = ψ[f]` with `ψ = a - b γ(·)(u)`
  set ψ : ℂ → ℂ := fun w => a * 1 + (-b) * γ w u
  have hψd : DifferentiableOn ℂ ψ (ball c₁ r₂) :=
    (differentiableOn_const _).add ((differentiableOn_const _).mul hcd)
  have hsph : ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball c₁ r₂) → ContinuousOn φ (sphere c₁ |R|) := by
    intro φ hφ
    refine hφ.continuousOn.mono fun z hz => ?_
    rw [mem_sphere, dist_eq_norm, abs_of_pos hR0] at hz
    rw [mem_ball, dist_eq_norm, hz]; exact hRr₂
  have hu : u = fcalc c₁ R fh ψ := by
    have e1 : fcalc c₁ R fh ψ = fcalc c₁ R fh (fun _ => a * 1) +
        fcalc c₁ R fh (fun w => (-b) * γ w u) :=
      fcalc_add c₁ ρ₁ R hρ₁ hR fh hfd (fun _ => a * 1) (fun w => (-b) * γ w u)
        continuousOn_const ((continuousOn_const).mul (hsph _ hcd))
    have e2 : fcalc c₁ R fh (fun _ => a * 1) = a • fcalc c₁ R fh (fun _ => 1) :=
      fcalc_smul c₁ R fh a (fun _ => 1)
    have e3 : fcalc c₁ R fh (fun w => (-b) * γ w u) = (-b) • fcalc c₁ R fh (fun w => γ w u) :=
      fcalc_smul c₁ R fh (-b) (fun w => γ w u)
    rw [e1, e2, e3, fcalc_one T c₁ ρ₁ R hρ₁ hR f fh hfd hfr]
    conv_lhs => rw [← hab, contourK_apply c₁ ρ₁ R hρ₁ hR fh hfd γ hγc u]
    simp only [smul_neg, neg_smul, mul_one]
  -- `T^m u = (w^m ψ)[f]`
  have hpow : ∀ m : ℕ, (T ^ m) u = fcalc c₁ R fh (fun w => w ^ m * ψ w) := by
    intro m
    induction m with
    | zero => simpa using hu
    | succ m ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih,
        T_fcalc T c₁ ρ₁ R r₂ hρ₁ hR hRr₂ f fh hfd hfr (fun w => w ^ m * ψ w)
          ((differentiableOn_pow m).mul hψd)]
      congr 1; funext w; ring
  -- a point of `U₂` off the circle
  set z₀ : ℂ := c₁ + ((R + ‖c₁ - c₂‖ + |ρ₂| + 1 : ℝ) : ℂ)
  have hz₀1 : ‖z₀ - c₁‖ = R + ‖c₁ - c₂‖ + |ρ₂| + 1 := by
    simp only [z₀, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
  have hz₀2 : ρ₂ < ‖z₀ - c₂‖ := by
    have := norm_sub_norm_le (z₀ - c₁) (c₂ - c₁)
    rw [show z₀ - c₁ - (c₂ - c₁) = z₀ - c₂ by ring, hz₀1, norm_sub_rev c₂ c₁] at this
    linarith [norm_nonneg (c₁ - c₂), le_abs_self ρ₂]
  have hz₀R : ‖z₀ - c₁‖ ≠ R := by
    rw [hz₀1]; linarith [norm_nonneg (c₁ - c₂), abs_nonneg ρ₂]
  have hzero : ∀ m : ℕ, γ z₀ ((T ^ m) u) = 0 := by
    intro m
    rw [hpow m]
    exact gamma_fcalc_zero T c₁ c₂ ρ₁ ρ₂ R hρ₁ hR hsep f g fh hfd hfr γ hγd hγr z₀ hz₀2 hz₀R
      (fun w => w ^ m * ψ w) (hsph _ ((differentiableOn_pow m).mul hψd))
  apply hg0
  apply hcu
  intro m
  have := hγr z₀ hz₀2 ((T ^ m) u)
  rw [← ContinuousLinearMap.mul_apply, ← pow_succ', hzero (m + 1), hzero m, mul_zero,
    sub_zero] at this
  exact this.symm

end Main

end MathFormal.Subspace.Pearcy
