import MathFormal.Subspace.KPS
import MathFormal.Subspace.HSOperator

/-!
# Theorem 6.1: witnesses from separated local spectra (circle version)

Let `T` act on a Hilbert space. Suppose `f̂` is analytic on `{|z - c| > r₁}` with
`T f̂(z) - z f̂(z) = f`, and `γ : ℂ → H →L[ℂ] ℂ` is analytic on `{|z - c| < r₂}` with
`γ(z)(T h) - z γ(z)(h) = ⟪g, h⟫`, where `r₁ < R < r₂`. Then

  `K = (2πi)⁻¹ ∮_{|z - c| = R} γ(z)(·) f̂(z) dz`

is a nonzero compact operator with `TK - KT = f ⊗ g`. (`γ(z)` plays the role of the local resolvent
of `g` for the adjoint.)
-/

open Filter Topology ContinuousLinearMap Metric
open scoped InnerProduct

namespace MathFormal.Subspace.Pearcy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "⟪" a ", " b "⟫" => @inner ℂ _ _ a b

/-- Continuous linear maps commute with circle integrals. -/
theorem clm_circleIntegral {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) (ψ : ℂ → E) (c : ℂ) (R : ℝ) (hψ : CircleIntegrable ψ c R) :
    L (∮ z in C(c, R), ψ z) = ∮ z in C(c, R), L (ψ z) := by
  unfold circleIntegral
  rw [← L.intervalIntegral_comp_comm hψ.out]
  simp only [map_smul]

/-- A circle integral of continuous compact-operator-valued functions is compact. -/
theorem isCompactOperator_circleIntegral (Φ : ℂ → H →L[ℂ] H) (c : ℂ) (R : ℝ)
    (hΦ : ∀ z ∈ sphere c |R|, IsCompactOperator (Φ z)) :
    IsCompactOperator ((∮ z in C(c, R), Φ z : H →L[ℂ] H)) := by
  classical
  set S := compactOperator (RingHom.id ℂ) H H
  have hS : IsClosed (S : Set (H →L[ℂ] H)) := isClosed_setOfPred_isCompactOperator
  haveI : CompleteSpace S := hS.completeSpace_coe
  let Φ' : ℂ → S := fun z => if h : IsCompactOperator (Φ z) then ⟨Φ z, h⟩ else 0
  have hΦ' : ∀ θ : ℝ, (S.subtypeₗᵢ (Φ' (circleMap c R θ))) = Φ (circleMap c R θ) := by
    intro θ
    have h := hΦ (circleMap c R θ) (circleMap_mem_sphere' c R θ)
    simp [Φ', h]
  have : (∮ z in C(c, R), Φ z : H →L[ℂ] H) = S.subtypeₗᵢ (∮ z in C(c, R), Φ' z) := by
    unfold circleIntegral
    rw [← S.subtypeₗᵢ.intervalIntegral_comp_comm]
    congr 1; funext θ
    rw [LinearIsometry.map_smul, hΦ']
  rw [this]
  exact (∮ z in C(c, R), Φ' z).2

/-- For a local resolvent `f̂` of `f` outside the disc of radius `r₁`, `∮ f̂ = -2πi f` on every
circle of radius `R > r₁`. -/
theorem circleIntegral_local_resolvent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (T : X →L[ℂ] X) (c : ℂ) (r₁ R : ℝ) (hr₁ : 0 < r₁)
    (h1 : r₁ < R) (f : X) (fh : ℂ → X) (hfd : DifferentiableOn ℂ fh {z | r₁ < ‖z - c‖})
    (hfr : ∀ z, r₁ < ‖z - c‖ → T (fh z) - z • fh z = f) :
    (∮ z in C(c, R), fh z) = -(2 * Real.pi * Complex.I) • f := by
  have hR : 0 < R := hr₁.trans h1
  -- the integral over every larger circle is the same
  have hsame : ∀ R' ≥ R, (∮ z in C(c, R'), fh z) = ∮ z in C(c, R), fh z := by
    intro R' hR'
    refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hR hR'
      Set.countable_empty ?_ ?_
    · intro z hz
      have : r₁ < ‖z - c‖ := by
        have := hz.2; rw [mem_ball, dist_eq_norm, not_lt] at this; linarith
      exact (hfd.differentiableAt (isOpen_lt continuous_const
        (continuous_id.sub continuous_const).norm |>.mem_nhds this)).continuousAt.continuousWithinAt
    · intro z hz
      have : r₁ < ‖z - c‖ := by
        have := hz.1.2; rw [mem_closedBall, dist_eq_norm, not_le] at this; linarith
      exact hfd.differentiableAt (isOpen_lt continuous_const
        (continuous_id.sub continuous_const).norm |>.mem_nhds this)
  -- `f̂(z) + f / (z - c)` is `O(1 / R'²)` on large circles
  set I := ∮ z in C(c, R), fh z
  have hsmall : ∀ ε > 0, ‖I + (2 * Real.pi * Complex.I) • f‖ ≤ ε := by
    intro ε hε
    set A := ‖T‖ + ‖c‖ with hA
    have hA0 : 0 ≤ A := by positivity
    -- choose a radius
    obtain ⟨R', hR'R, hR'big, hR'eps⟩ : ∃ R', R ≤ R' ∧ 2 * A + 1 + r₁ ≤ R' ∧
        2 * Real.pi * (A * ‖f‖) / (R' - A) ≤ ε := by
      set R' := max R (max (2 * A + 1 + r₁) (2 * Real.pi * (A * ‖f‖) / ε + A + 1))
      refine ⟨R', le_max_left _ _, le_max_of_le_right (le_max_left _ _), ?_⟩
      have hR'1 : 2 * Real.pi * (A * ‖f‖) / ε + A + 1 ≤ R' :=
        le_max_of_le_right (le_max_right _ _)
      have hpos : 0 < R' - A := by
        have : 0 ≤ 2 * Real.pi * (A * ‖f‖) / ε := by positivity
        linarith
      rw [div_le_iff₀ hpos]
      have : 2 * Real.pi * (A * ‖f‖) ≤ ε * (2 * Real.pi * (A * ‖f‖) / ε) := by
        rw [mul_div_cancel₀ _ hε.ne']
      nlinarith
    have hR'pos : 0 < R' := by linarith
    -- the pointwise bound on the circle `|z - c| = R'`
    have hpt : ∀ z ∈ sphere c R', ‖fh z + (z - c)⁻¹ • f‖ ≤ A * ‖f‖ / (R' * (R' - A)) := by
      intro z hz
      rw [mem_sphere, dist_eq_norm] at hz
      have hzr₁ : r₁ < ‖z - c‖ := by rw [hz]; linarith
      have heq := hfr z hzr₁
      have hzc0 : z - c ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
      -- `‖z‖ ≥ R' - ‖c‖`
      have hznorm : R' - ‖c‖ ≤ ‖z‖ := by
        have := norm_sub_le z c
        rw [hz] at this
        linarith
      -- `‖f̂(z)‖ ≤ ‖f‖ / (‖z‖ - ‖T‖)`
      have hzT : ‖T‖ < ‖z‖ := by linarith
      have hfnorm : ‖fh z‖ ≤ ‖f‖ / (‖z‖ - ‖T‖) := by
        rw [le_div_iff₀ (by linarith)]
        have h1 : z • fh z = T (fh z) - f := by rw [← heq]; abel
        have h2 : ‖z‖ * ‖fh z‖ ≤ ‖T‖ * ‖fh z‖ + ‖f‖ := by
          rw [← norm_smul, h1]
          calc ‖T (fh z) - f‖ ≤ ‖T (fh z)‖ + ‖f‖ := norm_sub_le _ _
            _ ≤ ‖T‖ * ‖fh z‖ + ‖f‖ := by gcongr; exact T.le_opNorm _
        linarith
      -- `f̂ + f/(z - c) = (T - c) f̂ / (z - c)`
      have hident : fh z + (z - c)⁻¹ • f = (z - c)⁻¹ • (T (fh z) - c • fh z) := by
        have : f = T (fh z) - z • fh z := heq.symm
        rw [this, smul_sub, smul_sub]
        have key : (z - c)⁻¹ • z • fh z - (z - c)⁻¹ • c • fh z = fh z := by
          rw [← smul_sub, ← sub_smul, smul_smul, inv_mul_cancel₀ hzc0, one_smul]
        rw [sub_eq_iff_eq_add.mp key]; abel
      rw [hident, norm_smul, norm_inv, hz]
      have hTc : ‖T (fh z) - c • fh z‖ ≤ A * ‖fh z‖ := by
        calc ‖T (fh z) - c • fh z‖ ≤ ‖T (fh z)‖ + ‖c • fh z‖ := norm_sub_le _ _
          _ ≤ ‖T‖ * ‖fh z‖ + ‖c‖ * ‖fh z‖ := by
              gcongr; exact T.le_opNorm _; rw [norm_smul]
          _ = A * ‖fh z‖ := by rw [hA]; ring
      have hden : R' - A ≤ ‖z‖ - ‖T‖ := by rw [hA]; linarith
      have hden0 : 0 < R' - A := by linarith
      calc R'⁻¹ * ‖T (fh z) - c • fh z‖ ≤ R'⁻¹ * (A * (‖f‖ / (‖z‖ - ‖T‖))) := by
            gcongr; exact hTc.trans (by gcongr)
        _ ≤ R'⁻¹ * (A * (‖f‖ / (R' - A))) := by
            gcongr
        _ = A * ‖f‖ / (R' * (R' - A)) := by field_simp
    -- integrate
    have hbd := circleIntegral.norm_integral_le_of_norm_le_const hR'pos.le hpt
    have hint1 : CircleIntegrable fh c R' := by
      refine ContinuousOn.circleIntegrable hR'pos.le ?_
      intro z hz
      rw [mem_sphere, dist_eq_norm] at hz
      have : r₁ < ‖z - c‖ := by rw [hz]; linarith
      exact (hfd.differentiableAt (isOpen_lt continuous_const
        (continuous_id.sub continuous_const).norm |>.mem_nhds this)).continuousAt.continuousWithinAt
    have hint2 : CircleIntegrable (fun z => (z - c)⁻¹ • f) c R' := by
      refine ContinuousOn.circleIntegrable hR'pos.le ?_
      intro z hz
      rw [mem_sphere, dist_eq_norm] at hz
      have hzc0 : z - c ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
      exact ((continuous_id.sub continuous_const).continuousAt.inv₀ hzc0).smul
        continuousAt_const |>.continuousWithinAt
    have hsplit : (∮ z in C(c, R'), (fh z + (z - c)⁻¹ • f)) =
        I + (2 * Real.pi * Complex.I) • f := by
      rw [circleIntegral.integral_add hint1 hint2, hsame R' hR'R,
        circleIntegral.integral_smul_const, circleIntegral.integral_sub_inv_of_mem_ball
          (mem_ball_self hR'pos)]
    rw [← hsplit]
    calc ‖∮ z in C(c, R'), (fh z + (z - c)⁻¹ • f)‖
        ≤ 2 * Real.pi * R' * (A * ‖f‖ / (R' * (R' - A))) := hbd
      _ = 2 * Real.pi * (A * ‖f‖) / (R' - A) := by
          field_simp
      _ ≤ ε := hR'eps
  have h0 : ‖I + (2 * Real.pi * Complex.I) • f‖ = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using hsmall ε hε) (norm_nonneg _)
  rw [norm_eq_zero, add_eq_zero_iff_eq_neg] at h0
  rw [h0, neg_smul]

/-- **Theorem 6.1** (contour witness, circle version), with the explicit operator. -/
theorem contour_witness_explicit (T : H →L[ℂ] H) (c : ℂ) (r₁ R r₂ : ℝ) (hr₁ : 0 < r₁) (h1 : r₁ < R)
    (h2 : R < r₂) (f g : H) (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (fh : ℂ → H) (hfd : DifferentiableOn ℂ fh {z | r₁ < ‖z - c‖})
    (hfr : ∀ z, r₁ < ‖z - c‖ → T (fh z) - z • fh z = f)
    (γ : ℂ → H →L[ℂ] ℂ) (hγd : DifferentiableOn ℂ γ (ball c r₂))
    (hγr : ∀ z ∈ ball c r₂, ∀ h, γ z (T h) - z * γ z h = ⟪g, h⟫) :
    IsCompactOperator ((2 * Real.pi * Complex.I)⁻¹ • ∮ z in C(c, R), (γ z).smulRight (fh z) :
        H →L[ℂ] H) ∧
      ((2 * Real.pi * Complex.I)⁻¹ • ∮ z in C(c, R), (γ z).smulRight (fh z) : H →L[ℂ] H) ≠ 0 ∧
      ∀ h, T (((2 * Real.pi * Complex.I)⁻¹ • ∮ z in C(c, R), (γ z).smulRight (fh z) :
          H →L[ℂ] H) h) -
        ((2 * Real.pi * Complex.I)⁻¹ • ∮ z in C(c, R), (γ z).smulRight (fh z) : H →L[ℂ] H)
          (T h) = ⟪g, h⟫ • f := by
  have hR : 0 < R := hr₁.trans h1
  -- continuity on the circle
  have hsph : ∀ z ∈ sphere c |R|, r₁ < ‖z - c‖ ∧ z ∈ ball c r₂ := by
    intro z hz
    rw [mem_sphere, dist_eq_norm, abs_of_pos hR] at hz
    exact ⟨by rw [hz]; exact h1, by rw [mem_ball, dist_eq_norm, hz]; exact h2⟩
  have hfc : ContinuousOn fh (sphere c |R|) := fun z hz =>
    (hfd.differentiableAt (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      |>.mem_nhds (hsph z hz).1)).continuousAt.continuousWithinAt
  have hγc : ContinuousOn γ (sphere c |R|) := fun z hz =>
    (hγd.differentiableAt (isOpen_ball.mem_nhds (hsph z hz).2)).continuousAt.continuousWithinAt
  set Φ : ℂ → H →L[ℂ] H := fun z => (γ z).smulRight (fh z)
  have hΦeq : ∀ z, Φ z = StrongDual.smulRightL ℂ H H (γ z) (fh z) := by
    intro z; ext x; simp [Φ]
  have hΦc : ContinuousOn Φ (sphere c |R|) := by
    have h2 : Continuous (fun p : (H →L[ℂ] ℂ) × H => StrongDual.smulRightL ℂ H H p.1 p.2) :=
      (StrongDual.smulRightL ℂ H H).continuous₂
    have h1 : ContinuousOn (fun z => (γ z, fh z)) (sphere c |R|) := hγc.prodMk hfc
    have h3 := h2.comp_continuousOn h1
    refine h3.congr fun z _ => ?_
    exact hΦeq z
  set K : H →L[ℂ] H := (2 * Real.pi * Complex.I)⁻¹ • ∮ z in C(c, R), Φ z
  have hKc : IsCompactOperator K := by
    have := isCompactOperator_circleIntegral Φ c R
      (fun z _ => isCompactOperator_rankOne (γ z) (fh z))
    exact this.smul _
  -- evaluation of `K`
  have hΦint : CircleIntegrable Φ c R := hΦc.circleIntegrable'
  have hKapp : ∀ h, K h = (2 * Real.pi * Complex.I)⁻¹ • ∮ z in C(c, R), γ z h • fh z := by
    intro h
    simp only [K, smul_apply]
    congr 1
    have := clm_circleIntegral (ContinuousLinearMap.apply ℂ H h) Φ c R hΦint
    simpa [Φ] using this
  -- `∮ γ(z) h = 0`
  have hγzero : ∀ h, (∮ z in C(c, R), γ z h) = 0 := by
    intro h
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le Set.countable_empty
      ?_ ?_
    · intro z hz
      have hz' : z ∈ ball c r₂ := by
        rw [mem_closedBall] at hz; rw [mem_ball]; linarith
      exact ((ContinuousLinearMap.apply ℂ ℂ h).differentiableAt.comp z
        (hγd.differentiableAt (isOpen_ball.mem_nhds hz'))).continuousAt.continuousWithinAt
    · intro z hz
      have hz' : z ∈ ball c r₂ := by
        have := hz.1; rw [mem_ball] at this ⊢; linarith
      exact (ContinuousLinearMap.apply ℂ ℂ h).differentiableAt.comp z
        (hγd.differentiableAt (isOpen_ball.mem_nhds hz'))
  -- `∮ f̂ = -2πi f`
  have hfint := circleIntegral_local_resolvent T c r₁ R hr₁ h1 f fh hfd hfr
  -- the commutator
  have hcomm : ∀ h, T (K h) - K (T h) = ⟪g, h⟫ • f := by
    intro h
    have hTint : CircleIntegrable (fun z => γ z h • fh z) c R :=
      (((ContinuousLinearMap.apply ℂ ℂ h).continuous.comp_continuousOn hγc).smul hfc).circleIntegrable'
    rw [hKapp, hKapp, map_smul, clm_circleIntegral T _ c R hTint, ← smul_sub]
    -- combine integrands
    have hint1 : CircleIntegrable (fun z => T (γ z h • fh z)) c R :=
      ((T.continuous.comp_continuousOn
        (((ContinuousLinearMap.apply ℂ ℂ h).continuous.comp_continuousOn hγc).smul hfc))).circleIntegrable'
    have hint2 : CircleIntegrable (fun z => γ z (T h) • fh z) c R :=
      (((ContinuousLinearMap.apply ℂ ℂ (T h)).continuous.comp_continuousOn hγc).smul hfc).circleIntegrable'
    rw [← circleIntegral.integral_sub hint1 hint2]
    have hpoint : Set.EqOn (fun z => T (γ z h • fh z) - γ z (T h) • fh z)
        (fun z => γ z h • f - ⟪g, h⟫ • fh z) (sphere c R) := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := hsph z (by rwa [abs_of_pos hR])
      show T (γ z h • fh z) - γ z (T h) • fh z = γ z h • f - ⟪g, h⟫ • fh z
      have e1 : T (fh z) = f + z • fh z := by rw [← hfr z hz1]; abel
      have e2 : γ z (T h) = ⟪g, h⟫ + z * γ z h := by rw [← hγr z hz2 h]; ring
      rw [map_smul, e1, e2, smul_add, add_smul, smul_smul, mul_comm (γ z h) z]
      abel
    rw [circleIntegral.integral_congr hR.le hpoint]
    have hint3 : CircleIntegrable (fun z => γ z h • f) c R :=
      (((ContinuousLinearMap.apply ℂ ℂ h).continuous.comp_continuousOn hγc).smul
        continuousOn_const).circleIntegrable'
    have hint4 : CircleIntegrable (fun z => ⟪g, h⟫ • fh z) c R :=
      (continuousOn_const.smul hfc).circleIntegrable'
    rw [circleIntegral.integral_sub hint3 hint4, circleIntegral.integral_smul_const,
      circleIntegral.integral_smul, hγzero h, zero_smul, zero_sub, hfint]
    have h2pi : (2 * Real.pi * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    simp only [smul_neg, neg_neg, smul_smul]
    congr 1
    field_simp
    try simp [neg_smul]
  refine ⟨hKc, ?_, hcomm⟩
  intro hK
  apply hf0
  have : ⟪g, g⟫ • f = 0 := by rw [← hcomm g, hK, zero_apply, zero_apply, map_zero, sub_zero]
  rcases smul_eq_zero.mp this with h | h
  · exact absurd (inner_self_eq_zero.mp h) hg0
  · exact h

/-- **Theorem 6.1** (contour witness, circle version). -/
theorem contour_witness (T : H →L[ℂ] H) (c : ℂ) (r₁ R r₂ : ℝ) (hr₁ : 0 < r₁) (h1 : r₁ < R)
    (h2 : R < r₂) (f g : H) (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (fh : ℂ → H) (hfd : DifferentiableOn ℂ fh {z | r₁ < ‖z - c‖})
    (hfr : ∀ z, r₁ < ‖z - c‖ → T (fh z) - z • fh z = f)
    (γ : ℂ → H →L[ℂ] ℂ) (hγd : DifferentiableOn ℂ γ (ball c r₂))
    (hγr : ∀ z ∈ ball c r₂, ∀ h, γ z (T h) - z * γ z h = ⟪g, h⟫) :
    ∃ K : H →L[ℂ] H, IsCompactOperator K ∧ K ≠ 0 ∧ ∀ h, T (K h) - K (T h) = ⟪g, h⟫ • f :=
  ⟨_, contour_witness_explicit T c r₁ R r₂ hr₁ h1 h2 f g hf0 hg0 fh hfd hfr γ hγd hγr⟩

end MathFormal.Subspace.Pearcy
