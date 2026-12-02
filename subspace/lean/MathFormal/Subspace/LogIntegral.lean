import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Log

/-!
# The log-integral theorem for bounded analytic functions in the upper half-plane

If `G` is bounded and continuous on the closed upper half-plane, analytic on the open half-plane,
and `G(z₀) ≠ 0` for some `Im z₀ > 0`, then `∫ log⁻ |G(x)| dx / (1 + x²) < ∞`.

The proof maps the disc to the half-plane, applies Jensen's inequality on circles of radius `r < 1`
and lets `r → 1` with Fatou's lemma.
-/

open MeasureTheory Filter Topology Real Complex Metric
open scoped ENNReal

namespace MathFormal.Subspace.LogInt

/-- **Jensen's inequality**: `log ‖g 0‖ ≤ circleAverage (log ‖g‖) 0 r`. -/
theorem jensen_ge (g : ℂ → ℂ) (r : ℝ) (hr : 0 < r) (hg : AnalyticOnNhd ℂ g (closedBall 0 r))
    (h0 : g 0 ≠ 0) : Real.log ‖g 0‖ ≤ circleAverage (fun z => Real.log ‖g z‖) 0 r := by
  have hr' : |r| = r := abs_of_pos hr
  rw [← hr'] at hg
  rw [hg.circleAverage_log_norm h0]
  refine le_add_of_nonneg_left (finsum_nonneg fun u => ?_)
  have hd : 0 ≤ MeromorphicOn.divisor g (closedBall 0 |r|) u :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg hg u
  by_cases hu : MeromorphicOn.divisor g (closedBall 0 |r|) u = 0
  · simp [hu]
  · have hmem : u ∈ closedBall (0 : ℂ) |r| :=
      (MeromorphicOn.divisor g (closedBall 0 |r|)).supportWithinDomain hu
    rw [mem_closedBall, dist_zero_right, hr'] at hmem
    refine mul_nonneg (by exact_mod_cast hd) ?_
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      rw [zero_sub, norm_neg]
      apply Real.log_nonneg
      rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul]
      exact hmem

/-- **Boundary bound on the disc** (Jensen + Fatou). -/
theorem disc_boundary_bound (g : ℂ → ℂ) (M : ℝ) (hM : 1 ≤ M)
    (hga : AnalyticOnNhd ℂ g (ball 0 1)) (h0 : g 0 ≠ 0)
    (hgb : ∀ w ∈ closedBall (0 : ℂ) 1, w ≠ 1 → ‖g w‖ ≤ M)
    (hgc : ∀ w ∈ closedBall (0 : ℂ) 1, w ≠ 1 → ContinuousWithinAt g (closedBall 0 1) w) :
    ∫⁻ t in Set.Ioo 0 (2 * π), ENNReal.ofReal (Real.log M - Real.log ‖g (circleMap 0 1 t)‖) ≤
      ENNReal.ofReal (2 * π * (Real.log M - Real.log ‖g 0‖)) := by
  set r : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  have hr0 : ∀ k, 0 < r k := fun k => by
    simp only [r]; have : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hr1 : ∀ k, r k < 1 := fun k => by
    simp only [r]
    have : 0 < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hrt : Tendsto r atTop (𝓝 1) := by
    have : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr
        (fun k => by simp; ring_nf)
    simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  set U : ℕ → ℝ → ℝ≥0∞ := fun k t =>
    ENNReal.ofReal (Real.log M - Real.log ‖g (circleMap 0 (r k) t)‖)
  have hsub : ∀ k, closedBall (0 : ℂ) (r k) ⊆ ball 0 1 := fun k =>
    closedBall_subset_ball (hr1 k)
  have hcircle_mem : ∀ k t, circleMap 0 (r k) t ∈ closedBall (0 : ℂ) 1 := fun k t => by
    rw [mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_pos (hr0 k)]
    exact (hr1 k).le
  have hcircle_ne : ∀ k t, circleMap 0 (r k) t ≠ 1 := fun k t h => by
    have := congrArg norm h
    rw [norm_circleMap_zero, abs_of_pos (hr0 k), norm_one] at this
    linarith [hr1 k]
  -- each radius
  have hk : ∀ k, ∫⁻ t in Set.Ioo 0 (2 * π), U k t ≤
      ENNReal.ofReal (2 * π * (Real.log M - Real.log ‖g 0‖)) := by
    intro k
    have hga' : AnalyticOnNhd ℂ g (closedBall 0 (r k)) := hga.mono (hsub k)
    have hint : CircleIntegrable (fun z => Real.log ‖g z‖) 0 (r k) := by
      have hm : MeromorphicOn g (sphere 0 |r k|) := by
        rw [abs_of_pos (hr0 k)]
        exact (hga'.mono sphere_subset_closedBall).meromorphicOn
      exact hm.circleIntegrable_log_norm
    have hJ := jensen_ge g (r k) (hr0 k) hga' h0
    have hnn : ∀ t, 0 ≤ Real.log M - Real.log ‖g (circleMap 0 (r k) t)‖ := fun t => by
      have h1 := hgb _ (hcircle_mem k t) (hcircle_ne k t)
      rcases eq_or_lt_of_le (norm_nonneg (g (circleMap 0 (r k) t))) with h | h
      · rw [← h, Real.log_zero]; linarith [Real.log_nonneg hM]
      · linarith [Real.log_le_log h h1]
    have hint' : IntervalIntegrable (fun t => Real.log ‖g (circleMap 0 (r k) t)‖) volume 0 (2 * π) :=
      hint
    have hconst : IntervalIntegrable (fun _ : ℝ => Real.log M) volume 0 (2 * π) :=
      intervalIntegrable_const
    have hii : IntervalIntegrable (fun t => Real.log M - Real.log ‖g (circleMap 0 (r k) t)‖)
        volume 0 (2 * π) := hconst.sub hint'
    have e1 : ∫⁻ t in Set.Ioo 0 (2 * π), U k t =
        ENNReal.ofReal (∫ t in (0 : ℝ)..2 * π, (Real.log M - Real.log ‖g (circleMap 0 (r k) t)‖)) := by
      rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal
        (hii.1) (Eventually.of_forall fun t => hnn t), intervalIntegral.integral_of_le
        (by positivity)]
    rw [e1]
    apply ENNReal.ofReal_le_ofReal
    rw [intervalIntegral.integral_sub hconst hint',
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hca := circleAverage_def (f := fun z => Real.log ‖g z‖) (c := 0) (R := r k)
    rw [smul_eq_mul] at hca
    have : ∫ t in (0 : ℝ)..2 * π, Real.log ‖g (circleMap 0 (r k) t)‖ =
        2 * π * circleAverage (fun z => Real.log ‖g z‖) 0 (r k) := by
      rw [hca]; field_simp
    rw [this]
    nlinarith [Real.pi_pos]
  -- Fatou
  have hmeas : ∀ k, AEMeasurable (U k) (volume.restrict (Set.Ioo 0 (2 * π))) := by
    intro k
    have hc : Continuous fun t => g (circleMap 0 (r k) t) := by
      refine (hga.continuousOn.mono (hsub k)).comp_continuous (continuous_circleMap 0 (r k))
        fun t => ?_
      rw [mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_pos (hr0 k)]
    exact ((measurable_const.sub (Real.measurable_log.comp hc.measurable.norm)).ennreal_ofReal)
      |>.aemeasurable
  have hfatou := lintegral_liminf_le' (u := atTop) hmeas
  have hlim : liminf (fun k => ∫⁻ t in Set.Ioo 0 (2 * π), U k t) atTop ≤
      ENNReal.ofReal (2 * π * (Real.log M - Real.log ‖g 0‖)) :=
    liminf_le_of_frequently_le' (Frequently.of_forall hk)
  refine le_trans (setLIntegral_mono' measurableSet_Ioo fun t ht => ?_) (hfatou.trans hlim)
  -- pointwise lower semicontinuity
  set w := circleMap 0 1 t
  have hw1 : w ≠ 1 := by
    intro h
    have : Complex.exp (t * I) = 1 := by simpa [w, circleMap] using h
    rw [Complex.exp_eq_one_iff] at this
    obtain ⟨n, hn⟩ := this
    have hn' : t = n * (2 * π) := by
      have := congrArg Complex.im hn
      simp at this
      linarith
    obtain ⟨h1, h2⟩ := ht
    have : (0 : ℝ) < n := by
      rw [hn'] at h1; exact pos_of_mul_pos_left h1 (by positivity) |> fun h => by
        by_contra hc; push Not at hc; nlinarith [Real.pi_pos]
    have : (n : ℝ) < 1 := by
      rw [hn'] at h2; nlinarith [Real.pi_pos]
    have : (0 : ℤ) < n := by exact_mod_cast ‹(0 : ℝ) < n›
    have : n < 1 := by exact_mod_cast ‹(n : ℝ) < 1›
    omega
  have hwm : w ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall, dist_zero_right]; simp [w]
  have hconv : Tendsto (fun k => g (circleMap 0 (r k) t)) atTop (𝓝 (g w)) := by
    have h1 : Tendsto (fun k => circleMap 0 (r k) t) atTop (𝓝[closedBall 0 1] w) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => hcircle_mem k t⟩
      have : Tendsto (fun k => ((r k : ℝ) : ℂ) * Complex.exp (t * I)) atTop
          (𝓝 (((1 : ℝ) : ℂ) * Complex.exp (t * I))) :=
        ((Complex.continuous_ofReal.tendsto 1).comp hrt).mul_const _
      simpa [circleMap, w] using this
    exact (hgc w hwm hw1).tendsto.comp h1
  by_cases hgw : g w = 0
  · rw [hgw, norm_zero, Real.log_zero, sub_zero]
    refine le_liminf_of_le (by isBoundedDefault) ?_
    have : ∀ᶠ k in atTop, ‖g (circleMap 0 (r k) t)‖ < 1 := by
      have := (continuous_norm.tendsto _).comp hconv
      rw [hgw, norm_zero] at this
      exact this.eventually (gt_mem_nhds one_pos)
    filter_upwards [this] with k hk
    apply ENNReal.ofReal_le_ofReal
    have : Real.log ‖g (circleMap 0 (r k) t)‖ ≤ 0 :=
      Real.log_nonpos (norm_nonneg _) hk.le
    linarith
  · have hlog : Tendsto (fun k => U k t) atTop
        (𝓝 (ENNReal.ofReal (Real.log M - Real.log ‖g w‖))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      refine tendsto_const_nhds.sub ?_
      exact ((Real.continuousAt_log (norm_ne_zero_iff.mpr hgw)).tendsto.comp
        ((continuous_norm.tendsto _).comp hconv))
    exact hlog.liminf_eq.symm.le

/-- The Möbius map from the disc onto the upper half-plane with `0 ↦ z₀`. -/
noncomputable def mob (z₀ w : ℂ) : ℂ := z₀.re + z₀.im * (I * (1 + w) / (1 - w))

theorem mob_zero (z₀ : ℂ) : mob z₀ 0 = z₀ := by
  simp [mob, Complex.ext_iff]

theorem mob_im (z₀ w : ℂ) : (mob z₀ w).im =
    z₀.im * ((1 - w.re ^ 2 - w.im ^ 2) / ((1 - w.re) ^ 2 + w.im ^ 2)) := by
  simp only [mob, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  rw [mul_div_assoc, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, zero_add, one_mul,
    Complex.div_re]
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
    Complex.sub_im, Complex.normSq_apply]
  rw [← add_div]
  congr 1 <;> ring

theorem mob_im_nonneg (z₀ : ℂ) (hz₀ : 0 < z₀.im) (w : ℂ) (hw : ‖w‖ ≤ 1) : 0 ≤ (mob z₀ w).im := by
  rw [mob_im]
  have h : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm w
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg w]
  apply mul_nonneg hz₀.le
  apply div_nonneg (by linarith) (by positivity)

theorem mob_im_pos (z₀ : ℂ) (hz₀ : 0 < z₀.im) (w : ℂ) (hw : ‖w‖ < 1) : 0 < (mob z₀ w).im := by
  rw [mob_im]
  have h : w.re ^ 2 + w.im ^ 2 < 1 := by
    have := Complex.sq_norm w
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg w]
  have hre : w.re < 1 := by nlinarith [sq_nonneg w.im]
  apply mul_pos hz₀
  apply div_pos (by linarith) (by nlinarith [sq_nonneg w.im])

theorem one_sub_ne_zero_of_norm (w : ℂ) (hw : ‖w‖ ≤ 1) (hw1 : w ≠ 1) : 1 - w ≠ 0 := by
  intro h; apply hw1; exact (sub_eq_zero.mp h).symm

theorem mob_differentiableAt (z₀ w : ℂ) (hw : 1 - w ≠ 0) : DifferentiableAt ℂ (mob z₀) w := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ => I * (1 + w)) w := by fun_prop
  have h2 : DifferentiableAt ℂ (fun w : ℂ => 1 - w) w := by fun_prop
  have h3 := h1.div h2 hw
  exact (differentiableAt_const (z₀.re : ℂ)).add ((differentiableAt_const (z₀.im : ℂ)).mul h3)

/-- Boundary values: `mob z₀ (e^{it}) = x₀ + y₀ tan ((t - π)/2)`. -/
theorem mob_circle (z₀ : ℂ) (t : ℝ) (ht : t ∈ Set.Ioo 0 (2 * π)) :
    mob z₀ (circleMap 0 1 t) = ((z₀.re + z₀.im * Real.tan ((t - π) / 2) : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := ht
  set u := t / 2
  have hu1 : 0 < u := by positivity
  have hu2 : u < π := by simp only [u]; linarith
  have hsu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu1 hu2
  have htan : Real.tan ((t - π) / 2) = -Real.cos u / Real.sin u := by
    rw [show (t - π) / 2 = u - π / 2 by simp only [u]; ring, Real.tan_eq_sin_div_cos,
      Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]
  have hc : Real.cos t = 1 - 2 * Real.sin u ^ 2 := by
    rw [show t = 2 * u by simp only [u]; ring, Real.cos_two_mul, Real.cos_sq']; ring
  have hs : Real.sin t = 2 * Real.sin u * Real.cos u := by
    rw [show t = 2 * u by simp only [u]; ring, Real.sin_two_mul]
  have hden : (1 : ℂ) - Complex.exp (t * I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, hc, Complex.zero_re] at this
    nlinarith
  have e1 : (-Real.cos u / Real.sin u) * (1 - Real.cos t) = -Real.sin t := by
    rw [hc, hs]; field_simp; ring
  have e2 : (-Real.cos u / Real.sin u) * Real.sin t = -(1 + Real.cos t) := by
    rw [hc, hs]; field_simp; nlinarith [Real.sin_sq_add_cos_sq u]
  have key : I * (1 + Complex.exp (t * I)) / (1 - Complex.exp (t * I)) =
      ((-Real.cos u / Real.sin u : ℝ) : ℂ) := by
    rw [div_eq_iff hden, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
        Complex.sub_re, Complex.sub_im]
      linarith
    · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
        Complex.sub_re, Complex.sub_im]
      linarith
  simp only [mob, circleMap, zero_add, Complex.ofReal_one, one_mul]
  rw [key, htan]
  push_cast; ring

theorem log_neg_le (M y : ℝ) (hM : 1 ≤ M) (hy : 0 ≤ y) (hyM : y ≤ M) :
    max 0 (-Real.log y) ≤ Real.log M - Real.log y := by
  have hlM : 0 ≤ Real.log M := Real.log_nonneg hM
  rcases hy.lt_or_eq with hy0 | hy0
  · have : Real.log y ≤ Real.log M := Real.log_le_log hy0 hyM
    apply max_le <;> linarith
  · rw [← hy0, Real.log_zero]; simp [hlM]

/-- **Log-integral theorem.** A bounded analytic function on the upper half-plane, continuous up
to the real axis and not identically zero, has `∫ log⁻|G(x)| dx/(1 + x²) < ∞`. -/
theorem halfplane_log_integral (G : ℂ → ℂ) (M : ℝ) (hM : 1 ≤ M)
    (hGd : DifferentiableOn ℂ G {z | 0 < z.im}) (hGc : ContinuousOn G {z | 0 ≤ z.im})
    (hGb : ∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ M) (z₀ : ℂ) (hz₀ : 0 < z₀.im) (hG0 : G z₀ ≠ 0) :
    ∫⁻ x : ℝ, ENNReal.ofReal (max 0 (-Real.log ‖G x‖) / (1 + x ^ 2)) < ∞ := by
  set x₀ := z₀.re
  set y₀ := z₀.im
  set g : ℂ → ℂ := fun w => G (mob z₀ w)
  have hUo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hga : AnalyticOnNhd ℂ g (ball 0 1) := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) isOpen_ball
    rw [mem_ball, dist_zero_right] at hw
    have h1 : 1 - w ≠ 0 := one_sub_ne_zero_of_norm w hw.le (by
      rintro rfl; simp at hw)
    exact ((hGd.differentiableAt (hUo.mem_nhds (mob_im_pos z₀ hz₀ w hw))).comp w
      (mob_differentiableAt z₀ w h1)).differentiableWithinAt
  have h0 : g 0 ≠ 0 := by simp only [g, mob_zero]; exact hG0
  have hmaps : ∀ v ∈ closedBall (0 : ℂ) 1, 0 ≤ (mob z₀ v).im := by
    intro v hv
    rw [mem_closedBall, dist_zero_right] at hv
    exact mob_im_nonneg z₀ hz₀ v hv
  have hgb : ∀ w ∈ closedBall (0 : ℂ) 1, w ≠ 1 → ‖g w‖ ≤ M := fun w hw _ =>
    hGb _ (hmaps w hw)
  have hgc : ∀ w ∈ closedBall (0 : ℂ) 1, w ≠ 1 → ContinuousWithinAt g (closedBall 0 1) w := by
    intro w hw hw1
    have hn : ‖w‖ ≤ 1 := by rwa [mem_closedBall, dist_zero_right] at hw
    exact (hGc (mob z₀ w) (hmaps w hw)).comp
      (mob_differentiableAt z₀ w (one_sub_ne_zero_of_norm w hn hw1)).continuousAt.continuousWithinAt
      (fun v hv => hmaps v hv)
  have hdisc := disc_boundary_bound g M hM hga h0 hgb hgc
  -- the boundary parametrization
  set f : ℝ → ℝ := fun t => x₀ + y₀ * Real.tan ((t - π) / 2)
  have hgf : ∀ t ∈ Set.Ioo 0 (2 * π), g (circleMap 0 1 t) = G (f t) := fun t ht => by
    simp only [g, f]; rw [mob_circle z₀ t ht]
  set L : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (max 0 (-Real.log ‖G x‖))
  have hA : ∫⁻ t in Set.Ioo 0 (2 * π), L (f t) < ∞ := by
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun t ht => ?_)
      (hdisc.trans_lt ENNReal.ofReal_lt_top)
    rw [hgf t ht]
    apply ENNReal.ofReal_le_ofReal
    exact log_neg_le M _ hM (norm_nonneg _) (hGb _ (by simp))
  -- change of variables
  have hcos : ∀ t ∈ Set.Ioo 0 (2 * π), Real.cos ((t - π) / 2) ≠ 0 := by
    intro t ht
    obtain ⟨h1, h2⟩ := ht
    apply (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  set f' : ℝ → ℝ := fun t => y₀ * (1 / Real.cos ((t - π) / 2) ^ 2 * (1 / 2))
  have hderiv : ∀ t ∈ Set.Ioo 0 (2 * π), HasDerivWithinAt f (f' t) (Set.Ioo 0 (2 * π)) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => (t - π) / 2) (1 / 2) t := by
      simpa using ((hasDerivAt_id t).sub_const π).div_const 2
    have h2 := (Real.hasDerivAt_tan (hcos t ht)).comp t h1
    exact ((h2.const_mul y₀).const_add x₀).hasDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioo 0 (2 * π)) := by
    intro t ht t' ht' he
    simp only [f] at he
    have he' : Real.tan ((t - π) / 2) = Real.tan ((t' - π) / 2) := by
      have := mul_left_cancel₀ hz₀.ne' (add_left_cancel he)
      exact this
    have hm : ∀ s ∈ Set.Ioo 0 (2 * π), (s - π) / 2 ∈ Set.Ioo (-(π / 2)) (π / 2) := by
      intro s hs; obtain ⟨a, b⟩ := hs; constructor <;> linarith
    have := Real.strictMonoOn_tan.injOn (hm t ht) (hm t' ht') he'
    linarith
  have himg : f '' Set.Ioo 0 (2 * π) = Set.univ := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    refine ⟨π + 2 * Real.arctan ((x - x₀) / y₀), ⟨?_, ?_⟩, ?_⟩
    · linarith [Real.neg_pi_div_two_lt_arctan ((x - x₀) / y₀)]
    · linarith [Real.arctan_lt_pi_div_two ((x - x₀) / y₀)]
    · simp only [f]
      rw [show (π + 2 * Real.arctan ((x - x₀) / y₀) - π) / 2 = Real.arctan ((x - x₀) / y₀) by ring,
        Real.tan_arctan]
      field_simp; ring
  set wt : ℝ → ℝ := fun x => 2 * y₀ / ((x - x₀) ^ 2 + y₀ ^ 2)
  have hJ : ∀ t ∈ Set.Ioo 0 (2 * π), |f' t| * wt (f t) = 1 := by
    intro t ht
    have hc := hcos t ht
    set s := (t - π) / 2
    simp only [f', wt, f]
    rw [abs_of_pos (by positivity), Real.tan_eq_sin_div_cos]
    have hsc := Real.sin_sq_add_cos_sq s
    have hcs : Real.cos s ^ 2 ≠ 0 := pow_ne_zero 2 hc
    rw [show x₀ + y₀ * (Real.sin s / Real.cos s) - x₀ = y₀ * (Real.sin s / Real.cos s) by ring]
    have e : (y₀ * (Real.sin s / Real.cos s)) ^ 2 + y₀ ^ 2 = y₀ ^ 2 / Real.cos s ^ 2 := by
      rw [eq_div_iff hcs, add_mul, mul_pow, div_pow, mul_assoc, div_mul_cancel₀ _ hcs]
      linear_combination y₀ ^ 2 * hsc
    rw [e]
    field_simp
    exact div_self hcs
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj
    (fun x => L x * ENNReal.ofReal (wt x))
  rw [himg, Measure.restrict_univ] at hcv
  have hB : ∫⁻ x, L x * ENNReal.ofReal (wt x) < ∞ := by
    rw [hcv]
    refine lt_of_le_of_lt (le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_)) hA
    rw [mul_comm (L (f t)), ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), hJ t ht,
      ENNReal.ofReal_one, one_mul]
  -- compare `1/(1 + x²)` with the Poisson weight
  set C := (2 + 2 * x₀ ^ 2 + y₀ ^ 2) / (2 * y₀)
  have hcmp : ∀ x : ℝ, ENNReal.ofReal (max 0 (-Real.log ‖G x‖) / (1 + x ^ 2)) ≤
      ENNReal.ofReal C * (L x * ENNReal.ofReal (wt x)) := by
    intro x
    have hL0 : 0 ≤ max 0 (-Real.log ‖G x‖) := le_max_left _ _
    have hpos : 0 < (x - x₀) ^ 2 + y₀ ^ 2 := by positivity
    have key : (1 + x ^ 2)⁻¹ ≤ C * wt x := by
      have e : C * wt x = (2 + 2 * x₀ ^ 2 + y₀ ^ 2) / ((x - x₀) ^ 2 + y₀ ^ 2) := by
        simp only [C, wt]; field_simp
      rw [e, inv_eq_one_div, div_le_div_iff₀ (by positivity) hpos]
      nlinarith [sq_nonneg (x + x₀), sq_nonneg x, sq_nonneg x₀, sq_nonneg y₀]
    have hC0 : 0 ≤ C := by simp only [C]; positivity
    have hw0 : 0 ≤ wt x := by simp only [wt]; positivity
    simp only [L]
    rw [← ENNReal.ofReal_mul hL0, ← ENNReal.ofReal_mul hC0]
    apply ENNReal.ofReal_le_ofReal
    rw [div_eq_mul_inv]
    calc max 0 (-Real.log ‖G x‖) * (1 + x ^ 2)⁻¹ ≤ max 0 (-Real.log ‖G x‖) * (C * wt x) :=
          mul_le_mul_of_nonneg_left key hL0
      _ = C * (max 0 (-Real.log ‖G x‖) * wt x) := by ring
  calc ∫⁻ x : ℝ, ENNReal.ofReal (max 0 (-Real.log ‖G x‖) / (1 + x ^ 2))
      ≤ ∫⁻ x, ENNReal.ofReal C * (L x * ENNReal.ofReal (wt x)) := lintegral_mono hcmp
    _ = ENNReal.ofReal C * ∫⁻ x, L x * ENNReal.ofReal (wt x) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB

end MathFormal.Subspace.LogInt
