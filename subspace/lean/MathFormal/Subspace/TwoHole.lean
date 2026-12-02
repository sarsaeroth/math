import MathFormal.Subspace.Rank3Main

/-!
# Two-hole Cauchy identity for decaying functions

If `a` is analytic outside the closed disc `|z - c₂| ≤ ρ₂` and `b` is analytic outside
`|z - c₁| ≤ ρ₁`, and both decay like `1/|z|` at `∞`, then for disjoint circles `C₁`, `C₂` around the
two discs,

  `∮_{C₁} a b + ∮_{C₂} a b = 0`.

The proof goes through the exterior Cauchy formula and Fubini on the torus.
-/

open Filter Topology Metric Function MeasureTheory

namespace MathFormal.Subspace.Pearcy

/-- Fubini for interval integrals of continuous functions. -/
theorem interval_swap (G : ℝ → ℝ → ℂ) (hG : Continuous (uncurry G)) (a b : ℝ) (hab : a ≤ b) :
    (∫ x in a..b, ∫ y in a..b, G x y) = ∫ y in a..b, ∫ x in a..b, G x y := by
  simp only [intervalIntegral.integral_of_le hab]
  have hint : Integrable (uncurry G)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc a b))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact integral_integral_swap hint

/-- Fubini for circle integrals. -/
theorem circleIntegral_swap (c₁ c₂ : ℂ) (R₁ R₂ : ℝ) (F : ℂ → ℂ → ℂ)
    (hF : ContinuousOn (uncurry F) (sphere c₁ |R₁| ×ˢ sphere c₂ |R₂|)) :
    (∮ w in C(c₁, R₁), ∮ z in C(c₂, R₂), F w z) = ∮ z in C(c₂, R₂), ∮ w in C(c₁, R₁), F w z := by
  set G : ℝ → ℝ → ℂ := fun θ φ =>
    (deriv (circleMap c₁ R₁) θ * deriv (circleMap c₂ R₂) φ) *
      F (circleMap c₁ R₁ θ) (circleMap c₂ R₂ φ)
  have hG : Continuous (uncurry G) := by
    have h1 : Continuous (fun p : ℝ × ℝ => F (circleMap c₁ R₁ p.1) (circleMap c₂ R₂ p.2)) := by
      have hm : Continuous (fun p : ℝ × ℝ => (circleMap c₁ R₁ p.1, circleMap c₂ R₂ p.2)) :=
        ((continuous_circleMap c₁ R₁).comp continuous_fst).prodMk
          ((continuous_circleMap c₂ R₂).comp continuous_snd)
      exact hF.comp_continuous hm fun p =>
        ⟨circleMap_mem_sphere' c₁ R₁ p.1, circleMap_mem_sphere' c₂ R₂ p.2⟩
    have h2 : Continuous (fun p : ℝ × ℝ => deriv (circleMap c₁ R₁) p.1 *
        deriv (circleMap c₂ R₂) p.2) := by
      simp only [deriv_circleMap]
      exact (((continuous_circleMap 0 R₁).comp continuous_fst).mul continuous_const).mul
        (((continuous_circleMap 0 R₂).comp continuous_snd).mul continuous_const)
    exact h2.mul h1
  have lhs : (∮ w in C(c₁, R₁), ∮ z in C(c₂, R₂), F w z) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ φ in (0 : ℝ)..2 * Real.pi, G θ φ := by
    unfold circleIntegral
    congr 1; funext θ
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    congr 1; funext φ
    simp only [G, smul_eq_mul]; ring
  have rhs : (∮ z in C(c₂, R₂), ∮ w in C(c₁, R₁), F w z) =
      ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, G θ φ := by
    unfold circleIntegral
    congr 1; funext φ
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    congr 1; funext θ
    simp only [G, smul_eq_mul]; ring
  rw [lhs, rhs, interval_swap G hG 0 (2 * Real.pi) (by positivity)]

/-- **Exterior Cauchy formula** for a function analytic outside a disc and decaying at `∞`. -/
theorem exterior_cauchy (c : ℂ) (ρ R : ℝ) (hρ : 0 < ρ) (hR : ρ < R) (b : ℂ → ℂ)
    (hb : DifferentiableOn ℂ b {z | ρ < ‖z - c‖}) (C A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hbd : ∀ z, A < ‖z‖ → ‖b z‖ ≤ C / (‖z‖ - A)) (w : ℂ) (hw : R < ‖w - c‖) :
    (∮ z in C(c, R), (z - w)⁻¹ * b z) = -(2 * Real.pi * Complex.I) * b w := by
  set U := {z : ℂ | ρ < ‖z - c‖}
  have hUo : IsOpen U := isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have hR0 : 0 < R := hρ.trans hR
  have hwU : w ∈ U := show ρ < ‖w - c‖ by linarith
  have hF : DifferentiableOn ℂ (dslope b w) U :=
    (Complex.differentiableOn_dslope (hUo.mem_nhds hwU)).mpr hb
  have hFeq : ∀ z, z ≠ w → dslope b w z = (z - w)⁻¹ * b z - b w • (z - w)⁻¹ := by
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hz]
  set d := ‖w - c‖
  have hsame : ∀ R' ≥ R, (∮ z in C(c, R'), dslope b w z) = ∮ z in C(c, R), dslope b w z := by
    intro R' hR'
    refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hR0 hR'
      Set.countable_empty ?_ ?_
    · refine hF.continuousOn.mono fun z hz => ?_
      simp only [Set.mem_sdiff, mem_closedBall, mem_ball, not_lt, dist_eq_norm] at hz
      show ρ < ‖z - c‖
      linarith [hz.2]
    · intro z hz
      simp only [Set.diff_empty, Set.mem_sdiff, mem_ball, mem_closedBall, not_le,
        dist_eq_norm] at hz
      exact hF.differentiableAt (hUo.mem_nhds (show ρ < ‖z - c‖ by linarith [hz.2]))
  -- continuity on circles avoiding `w`
  have hcont : ∀ R' : ℝ, R ≤ R' → R' ≠ d →
      ContinuousOn (fun z => (z - w)⁻¹) (sphere c |R'|) ∧
      ContinuousOn (fun z => (z - w)⁻¹ * b z) (sphere c |R'|) := by
    intro R' hRR' hR'd
    have hR'0 : 0 < R' := by linarith
    have hne : ∀ z ∈ sphere c |R'|, z - w ≠ 0 := by
      intro z hz h
      rw [sub_eq_zero] at h
      rw [h, mem_sphere, dist_eq_norm, abs_of_pos hR'0] at hz
      exact hR'd hz.symm
    have h1 : ContinuousOn (fun z => (z - w)⁻¹) (sphere c |R'|) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hne
    refine ⟨h1, h1.mul ?_⟩
    exact hb.continuousOn.mono fun z hz => by
      rw [mem_sphere, dist_eq_norm, abs_of_pos hR'0] at hz
      show ρ < ‖z - c‖
      linarith
  have hsplit : ∀ R' : ℝ, R ≤ R' → R' ≠ d → (∮ z in C(c, R'), dslope b w z) =
      (∮ z in C(c, R'), (z - w)⁻¹ * b z) - b w • ∮ z in C(c, R'), (z - w)⁻¹ := by
    intro R' h1 h2
    have hR'0 : 0 < R' := by linarith
    obtain ⟨c1, c2⟩ := hcont R' h1 h2
    have heq : Set.EqOn (dslope b w) (fun z => (z - w)⁻¹ * b z - b w • (z - w)⁻¹)
        (sphere c R') := by
      intro z hz
      apply hFeq
      rintro rfl
      rw [mem_sphere, dist_eq_norm] at hz
      exact h2 hz.symm
    have i1 : CircleIntegrable (fun z => (z - w)⁻¹ * b z) c R' := c2.circleIntegrable'
    have i2 : CircleIntegrable (fun z => b w • (z - w)⁻¹) c R' :=
      (c1.const_smul (b w)).circleIntegrable'
    rw [circleIntegral.integral_congr hR'0.le heq, circleIntegral.integral_sub i1 i2,
      circleIntegral.integral_smul]
  have hout : (∮ z in C(c, R), (z - w)⁻¹) = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR0.le
      Set.countable_empty ?_ ?_
    · refine (continuousOn_id.sub continuousOn_const).inv₀ fun z hz h => ?_
      have h' : z = w := by simpa [sub_eq_zero] using h
      rw [h', mem_closedBall, dist_eq_norm] at hz
      linarith
    · intro z hz
      have hz' : z ∈ ball c R := hz.1
      refine (differentiableAt_id.sub_const w).inv fun h => ?_
      have h' : z = w := by simpa [sub_eq_zero] using h
      rw [h', mem_ball, dist_eq_norm] at hz'
      linarith
  have hbase := hsplit R le_rfl (ne_of_lt hw)
  rw [hout, smul_zero, sub_zero] at hbase
  have key : ∀ R' : ℝ, max R d < R' →
      (∮ z in C(c, R), (z - w)⁻¹ * b z) + 2 * Real.pi * Complex.I * b w =
        ∮ z in C(c, R'), (z - w)⁻¹ * b z := by
    intro R' hR'
    have h1 : R ≤ R' := (le_max_left R d).trans hR'.le
    have h2 : R' ≠ d := ne_of_gt ((le_max_right R d).trans_lt hR')
    have e1 := hsplit R' h1 h2
    have hwb : w ∈ ball c R' := by
      rw [mem_ball, dist_eq_norm]; exact (le_max_right R d).trans_lt hR'
    rw [circleIntegral.integral_sub_inv_of_mem_ball hwb, hsame R' h1, hbase, smul_eq_mul] at e1
    linear_combination e1
  set κ := (∮ z in C(c, R), (z - w)⁻¹ * b z) + 2 * Real.pi * Complex.I * b w
  set M₀ := 2 * (d + ‖c‖ + A) + R + 1
  have hκ : κ = 0 := by
    refine eq_zero_of_norm_le_div κ (8 * Real.pi * C) 0 M₀ fun t ht ht0 => ?_
    have hd0 : 0 ≤ d := norm_nonneg _
    have htR : max R d < t := by
      apply max_lt <;> simp only [M₀] at ht <;> linarith [norm_nonneg c]
    rw [key t htR, sub_zero]
    have hbound : ∀ z ∈ sphere c t, ‖(z - w)⁻¹ * b z‖ ≤ 2 / t * (2 * C / t) := by
      intro z hz
      rw [mem_sphere, dist_eq_norm] at hz
      have hzw : t / 2 ≤ ‖z - w‖ := by
        have := norm_sub_norm_le (z - c) (w - c)
        rw [show z - c - (w - c) = z - w by ring, hz] at this
        simp only [M₀] at ht
        linarith [norm_nonneg c]
      have hzA : t / 2 ≤ ‖z‖ - A := by
        have := norm_sub_le z c
        rw [hz] at this
        simp only [M₀] at ht
        linarith
      have hzA' : A < ‖z‖ := by linarith
      rw [norm_mul, norm_inv]
      apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
      · rw [show (2 : ℝ) / t = 1 / (t / 2) by field_simp]
        rw [← one_div]
        exact one_div_le_one_div_of_le (by positivity) hzw
      · calc ‖b z‖ ≤ C / (‖z‖ - A) := hbd z hzA'
          _ ≤ C / (t / 2) := div_le_div_of_nonneg_left hC (by positivity) hzA
          _ = 2 * C / t := by field_simp
    have := circleIntegral.norm_integral_le_of_norm_le_const ht0.le hbound
    calc _ ≤ 2 * Real.pi * t * (2 / t * (2 * C / t)) := this
      _ = 8 * Real.pi * C / t := by field_simp; ring
  linear_combination hκ


/-- **Two-hole identity.** -/
theorem two_hole (c₁ c₂ : ℂ) (ρ₁ ρ₂ R₁ R₂ : ℝ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (h1 : ρ₁ < R₁)
    (h2 : ρ₂ < R₂) (hsep : R₁ + R₂ < ‖c₁ - c₂‖) (a b : ℂ → ℂ)
    (ha : DifferentiableOn ℂ a {z | ρ₂ < ‖z - c₂‖}) (hb : DifferentiableOn ℂ b {z | ρ₁ < ‖z - c₁‖})
    (Ca Aa : ℝ) (hCa : 0 ≤ Ca) (hAa : 0 ≤ Aa) (had : ∀ z, Aa < ‖z‖ → ‖a z‖ ≤ Ca / (‖z‖ - Aa))
    (Cb Ab : ℝ) (hCb : 0 ≤ Cb) (hAb : 0 ≤ Ab) (hbd : ∀ z, Ab < ‖z‖ → ‖b z‖ ≤ Cb / (‖z‖ - Ab)) :
    (∮ z in C(c₁, R₁), a z * b z) + (∮ z in C(c₂, R₂), a z * b z) = 0 := by
  have hR₁ : 0 < R₁ := hρ₁.trans h1
  have hR₂ : 0 < R₂ := hρ₂.trans h2
  -- points of one circle lie outside the other disc
  have hout₂ : ∀ z ∈ sphere c₂ R₂, R₁ < ‖z - c₁‖ := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    have := norm_sub_norm_le (c₁ - c₂) (z - c₂)
    rw [show c₁ - c₂ - (z - c₂) = -(z - c₁) by ring, norm_neg, hz] at this
    linarith
  have hout₁ : ∀ w ∈ sphere c₁ R₁, R₂ < ‖w - c₂‖ := by
    intro w hw
    rw [mem_sphere, dist_eq_norm] at hw
    have := norm_sub_norm_le (c₁ - c₂) (c₁ - w)
    rw [show c₁ - c₂ - (c₁ - w) = w - c₂ by ring, norm_sub_rev c₁ w, hw] at this
    linarith
  have hbrep : ∀ z ∈ sphere c₂ R₂, b z =
      -(2 * Real.pi * Complex.I)⁻¹ * ∮ w in C(c₁, R₁), (w - z)⁻¹ * b w := by
    intro z hz
    rw [exterior_cauchy c₁ ρ₁ R₁ hρ₁ h1 b hb Cb Ab hCb hAb hbd z (hout₂ z hz)]
    have h2pi : (2 * Real.pi * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp
  have harep : ∀ w ∈ sphere c₁ R₁, (∮ z in C(c₂, R₂), (w - z)⁻¹ * a z) =
      2 * Real.pi * Complex.I * a w := by
    intro w hw
    have e := exterior_cauchy c₂ ρ₂ R₂ hρ₂ h2 a ha Ca Aa hCa hAa had w (hout₁ w hw)
    have e2 : (fun z => (w - z)⁻¹ * a z) = fun z => (-1 : ℂ) • ((z - w)⁻¹ * a z) := by
      funext z; rw [← neg_sub z w, inv_neg, smul_eq_mul]; ring
    rw [e2, circleIntegral.integral_smul, e, smul_eq_mul]
    ring
  -- continuity on the torus
  have hac : ContinuousOn a (sphere c₂ |R₂|) := ha.continuousOn.mono fun z hz => by
    rw [mem_sphere, dist_eq_norm, abs_of_pos hR₂] at hz
    show ρ₂ < ‖z - c₂‖; rw [hz]; exact h2
  have hbc : ContinuousOn b (sphere c₁ |R₁|) := hb.continuousOn.mono fun z hz => by
    rw [mem_sphere, dist_eq_norm, abs_of_pos hR₁] at hz
    show ρ₁ < ‖z - c₁‖; rw [hz]; exact h1
  set F : ℂ → ℂ → ℂ := fun w z => a z * ((w - z)⁻¹ * b w)
  have hF : ContinuousOn (uncurry F) (sphere c₁ |R₁| ×ˢ sphere c₂ |R₂|) := by
    have hne : ∀ p ∈ sphere c₁ |R₁| ×ˢ sphere c₂ |R₂|, p.1 - p.2 ≠ 0 := by
      rintro ⟨w, z⟩ ⟨hw, hz⟩ h
      have hwz : w = z := sub_eq_zero.mp h
      subst hwz
      rw [abs_of_pos hR₁] at hw
      have := hout₁ w hw
      rw [abs_of_pos hR₂, mem_sphere, dist_eq_norm] at hz
      linarith
    have h1' : ContinuousOn (fun p : ℂ × ℂ => a p.2) (sphere c₁ |R₁| ×ˢ sphere c₂ |R₂|) :=
      hac.comp continuousOn_snd (fun p (hp : p ∈ sphere c₁ |R₁| ×ˢ sphere c₂ |R₂|) => hp.2)
    have h3' : ContinuousOn (fun p : ℂ × ℂ => b p.1) (sphere c₁ |R₁| ×ˢ sphere c₂ |R₂|) :=
      hbc.comp continuousOn_fst (fun p (hp : p ∈ sphere c₁ |R₁| ×ˢ sphere c₂ |R₂|) => hp.1)
    have h2' : ContinuousOn (fun p : ℂ × ℂ => (p.1 - p.2)⁻¹)
        (sphere c₁ |R₁| ×ˢ sphere c₂ |R₂|) :=
      (continuousOn_fst.sub continuousOn_snd).inv₀ hne
    exact h1'.mul (h2'.mul h3')
  -- the computation
  have stepA : (∮ z in C(c₂, R₂), a z * b z) =
      -(2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(c₂, R₂), ∮ w in C(c₁, R₁), F w z := by
    rw [← smul_eq_mul (-(2 * Real.pi * Complex.I)⁻¹), ← circleIntegral.integral_smul]
    refine circleIntegral.integral_congr hR₂.le fun z hz => ?_
    show a z * b z = (-(2 * Real.pi * Complex.I)⁻¹) • ∮ w in C(c₁, R₁), F w z
    have e : (fun w => F w z) = fun w => a z • ((w - z)⁻¹ * b w) := by
      funext w; simp only [F, smul_eq_mul]
    rw [hbrep z hz, e, circleIntegral.integral_smul, smul_eq_mul, smul_eq_mul]
    ring
  have stepC : (∮ w in C(c₁, R₁), ∮ z in C(c₂, R₂), F w z) =
      2 * Real.pi * Complex.I * ∮ w in C(c₁, R₁), a w * b w := by
    rw [← smul_eq_mul (2 * Real.pi * Complex.I), ← circleIntegral.integral_smul]
    refine circleIntegral.integral_congr hR₁.le fun w hw => ?_
    have e : (fun z => F w z) = fun z => b w • ((w - z)⁻¹ * a z) := by
      funext z; simp only [F, smul_eq_mul]; ring
    show (∮ z in C(c₂, R₂), F w z) = (2 * Real.pi * Complex.I) • (a w * b w)
    rw [e, circleIntegral.integral_smul, harep w hw, smul_eq_mul, smul_eq_mul]
    ring
  rw [stepA, ← circleIntegral_swap c₁ c₂ R₁ R₂ F hF, stepC]
  have h2pi : (2 * Real.pi * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp
  ring

end MathFormal.Subspace.Pearcy
