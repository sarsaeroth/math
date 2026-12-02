import MathFormal.Subspace.WindowedGauss
import MathFormal.Subspace.WindowedUnique
import MathFormal.Subspace.LogIntegral
import MathFormal.Subspace.BishopLower

/-!
# Theorem 4.1 of the Bishop paper: windowed quasi-analyticity

Let `σ(α) = ∞`, `f ≠ 0`, and `φ ∈ L¹(𝕋)` vanish on a nonempty open arc. If
`sup_n |φ̂(n)| ‖T̃ⁿ f‖ < ∞`, then `φ = 0`.
-/

open MeasureTheory Filter Topology Real Complex Metric
open scoped ENNReal

namespace MathFormal.Subspace.Windowed

open MathFormal.Subspace.Bishop

/-- Fourier coefficients on `𝕋 = ℝ/ℤ`. -/
noncomputable def coef (φ : Circ → ℂ) (m : ℤ) : ℂ := ∫ t, φ t * fourier (-m) t

/-- The pull-back of `φ` to `ℝ` around `c`. -/
noncomputable def psiOf (φ : Circ → ℂ) (c : Circ) (θ : ℝ) : ℂ := φ (c + θ)

theorem integrableOn_psiOf (φ : Circ → ℂ) (hφ : Integrable φ) (c : Circ) :
    IntegrableOn (psiOf φ c) (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)) := by
  have h1 : Integrable (fun t : Circ => φ (c + t)) := hφ.comp_add_left c
  have mp := AddCircle.measurePreserving_mk (T := (1 : ℝ)) (-(1 / 2))
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at mp
  exact (mp.integrable_comp h1.aestronglyMeasurable).mpr h1

theorem fourier_neg_shift (m : ℤ) (c₀ θ : ℝ) :
    fourier (-m) (((c₀ : ℝ) : Circ) + (θ : Circ)) =
      Complex.exp (-2 * π * I * m * c₀) * Complex.exp (-2 * π * I * (m : ℂ) * θ) := by
  rw [← AddCircle.coe_add, fourier_coe_apply, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **Coefficients of `φ` are values of `Φ`**, up to a unimodular factor. -/
theorem coef_eq (φ : Circ → ℂ) (hφ : Integrable φ) (c₀ b : ℝ) (hb0 : 0 ≤ b) (hb : b < 1 / 2)
    (hvan : ∀ᵐ θ ∂((volume : Measure ℝ).restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))),
      b < |θ| → φ ((c₀ : Circ) + θ) = 0) (m : ℤ) :
    coef φ m = Complex.exp (-2 * π * I * m * c₀) * Phi (psiOf φ (c₀ : Circ)) b m := by
  have h1 : coef φ m = ∫ t : Circ, φ ((c₀ : Circ) + t) * fourier (-m) ((c₀ : Circ) + t) := by
    unfold coef
    exact (integral_add_left_eq_self (μ := (volume : Measure Circ))
      (fun t => φ t * fourier (-m) t) (c₀ : Circ)).symm
  have h2 := AddCircle.integral_preimage (T := (1 : ℝ)) (-(1 / 2))
    (fun t : Circ => φ ((c₀ : Circ) + t) * fourier (-m) ((c₀ : Circ) + t))
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h2
  rw [h1, ← h2]
  simp_rw [fourier_neg_shift]
  have e : ∀ θ : ℝ, φ ((c₀ : Circ) + θ) * (Complex.exp (-2 * π * I * m * c₀) *
      Complex.exp (-2 * π * I * (m : ℂ) * θ)) =
      Complex.exp (-2 * π * I * m * c₀) *
        (psiOf φ (c₀ : Circ) θ * Complex.exp (-2 * π * I * (m : ℂ) * θ)) :=
    fun θ => by simp only [psiOf]; ring
  simp_rw [e]
  rw [integral_const_mul]
  refine congrArg (fun z => Complex.exp (-2 * π * I * m * c₀) * z) ?_
  unfold Phi
  have hsub : Set.Icc (-b) b ⊆ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) := fun θ hθ =>
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine setIntegral_eq_of_subset_of_ae_diff_eq_zero measurableSet_Ioc.nullMeasurableSet hsub ?_
  rw [ae_restrict_iff' measurableSet_Ioc] at hvan
  filter_upwards [hvan] with θ hθ hmem
  have hθb : b < |θ| := by
    by_contra h; push Not at h; exact hmem.2 (abs_le.mp h)
  simp only [psiOf]
  rw [hθ hmem.1 hθb, zero_mul]

/-- `ψ = 0` a.e. on `[-b, b]` forces `φ = 0` a.e. -/
theorem phi_ae_zero (φ : Circ → ℂ) (hφ : Integrable φ) (c₀ b : ℝ) (hb0 : 0 ≤ b) (hb : b < 1 / 2)
    (hvan : ∀ᵐ θ ∂((volume : Measure ℝ).restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))),
      b < |θ| → φ ((c₀ : Circ) + θ) = 0)
    (hψ : ∀ᵐ θ ∂((volume : Measure ℝ).restrict (Set.Icc (-b) b)), psiOf φ (c₀ : Circ) θ = 0) :
    φ =ᵐ[volume] 0 := by
  set c : Circ := (c₀ : Circ)
  have hall : ∀ᵐ θ : ℝ ∂((volume : Measure ℝ).restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))),
      φ (c + (θ : Circ)) = 0 := by
    rw [ae_restrict_iff' (measurableSet_Ioc : MeasurableSet (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)))]
      at hvan ⊢
    rw [ae_restrict_iff' (measurableSet_Icc : MeasurableSet (Set.Icc (-b) b))] at hψ
    filter_upwards [hvan, hψ] with θ h1 h2 hmem
    by_cases hθ : θ ∈ Set.Icc (-b) b
    · exact h2 hθ
    · apply h1 hmem
      by_contra h; push Not at h; exact hθ (abs_le.mp h)
  have hm : AEMeasurable (fun t : Circ => ‖φ t‖ₑ) := hφ.aestronglyMeasurable.eNorm
  have h2 := AddCircle.lintegral_preimage (T := (1 : ℝ)) (-(1 / 2)) (fun t : Circ => ‖φ (c + t)‖ₑ)
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h2
  have hl : ∫⁻ t : Circ, ‖φ t‖ₑ = 0 := by
    rw [← lintegral_add_left_eq_self (μ := (volume : Measure Circ)) (fun t => ‖φ t‖ₑ) c, ← h2]
    rw [lintegral_congr_ae (g := fun _ => (0 : ℝ≥0∞)) ?_, lintegral_zero]
    filter_upwards [hall] with θ h
    simp [h]
  rw [lintegral_eq_zero_iff' hm] at hl
  filter_upwards [hl] with t ht
  simpa using ht

/-- The real zeros of a nonzero entire function form a null set. -/
theorem volume_real_zeros (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hne : ∃ z, F z ≠ 0) :
    (volume : Measure ℝ) {x : ℝ | F x = 0} = 0 := by
  set Z := {x : ℝ | F x = 0}
  have hA : AnalyticOnNhd ℂ F Set.univ := fun z _ => hF.analyticAt z
  have hiso : ∀ x ∈ Z, ∀ᶠ y : ℝ in 𝓝[≠] x, F (y : ℂ) ≠ 0 := by
    intro x hx
    rcases (hA (x : ℂ) trivial).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      obtain ⟨z, hz⟩ := hne
      have := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial h
      exact hz (this trivial)
    · have ht : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto x).mono_left
          nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun y hy h =>
            hy (Complex.ofReal_injective h)⟩
      exact ht.eventually h
  have hdisc : DiscreteTopology Z := by
    rw [discreteTopology_subtype_iff]
    intro x hx
    rw [Filter.inf_principal_eq_bot]
    filter_upwards [hiso x hx] with y hy hyZ
    exact hy hyZ
  have hc : Z.Countable := by
    have : Countable Z := (TopologicalSpace.separableSpace_iff_countable).mp inferInstance
    exact Set.countable_coe_iff.mp this
  exact hc.measure_zero _

/-- From `‖T̃^{±n} f‖^p ≥ e^{pc} N/4` and `|φ̂| ‖T̃^{±n} f‖ ≤ C` to `|φ̂| ≤ K e^{-c}`. -/
theorem coef_small (a : ℝ) (ha : 0 ≤ a) (X : ℝ≥0∞) (pr c Nr C : ℝ) (hpr : 0 < pr)
    (hNr : 0 < Nr) (hC : 0 ≤ C)
    (hX : ENNReal.ofReal (Real.exp (pr * c)) * (ENNReal.ofReal Nr / 2 / 2) ≤ X ^ pr)
    (hb : ENNReal.ofReal a * X ≤ ENNReal.ofReal C) :
    a ≤ C * (Nr / 4) ^ (-(1 / pr)) * Real.exp (-c) := by
  rcases ha.lt_or_eq with ha0 | ha0
  · have hY : 0 < Real.exp (pr * c) * (Nr / 4) := by positivity
    have hX' : ENNReal.ofReal (Real.exp (pr * c) * (Nr / 4)) ≤ X ^ pr := by
      refine le_trans (le_of_eq ?_) hX
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      rw [show Nr / 4 = Nr / 2 / 2 by ring, ENNReal.ofReal_div_of_pos two_pos,
        ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
    have hXtop : X ≠ ∞ := by
      intro h
      rw [h] at hb
      rw [ENNReal.mul_top (by simpa using ha0)] at hb
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hb)
    set Xr := X.toReal
    have hXe : X = ENNReal.ofReal Xr := (ENNReal.ofReal_toReal hXtop).symm
    have hXr0 : 0 ≤ Xr := ENNReal.toReal_nonneg
    rw [hXe, ENNReal.ofReal_rpow_of_nonneg hXr0 hpr.le] at hX'
    have h1 : Real.exp (pr * c) * (Nr / 4) ≤ Xr ^ pr :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hX'
    have h2 : Real.exp c * (Nr / 4) ^ (1 / pr) ≤ Xr := by
      have := Real.rpow_le_rpow hY.le h1 (by positivity : (0 : ℝ) ≤ 1 / pr)
      rw [← Real.rpow_mul hXr0, mul_one_div_cancel hpr.ne', Real.rpow_one,
        Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul,
        show pr * c * (1 / pr) = c by field_simp] at this
      exact this
    rw [hXe, ← ENNReal.ofReal_mul ha0.le] at hb
    have h3 : a * Xr ≤ C := (ENNReal.ofReal_le_ofReal_iff hC).mp hb
    have hpos : 0 < Real.exp c * (Nr / 4) ^ (1 / pr) := by positivity
    have h4 : a * (Real.exp c * (Nr / 4) ^ (1 / pr)) ≤ C :=
      (mul_le_mul_of_nonneg_left h2 ha0.le).trans h3
    have e : C * (Nr / 4) ^ (-(1 / pr)) * Real.exp (-c) = C / (Real.exp c * (Nr / 4) ^ (1 / pr)) := by
      rw [Real.rpow_neg (by positivity), Real.exp_neg]; field_simp
    rw [e, le_div_iff₀ hpos]
    linarith
  · rw [← ha0]; positivity

theorem summable_log_err (L₀ : ℝ) :
    Summable fun n : ℕ => (L₀ + Real.log (2 + n)) / (4 * (1 + (n : ℝ) ^ 2)) := by
  have h1 : Summable fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ (3 / 2 : ℝ) := by
    have := (Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 3 / 2 by norm_num))
    have h := (summable_nat_add_iff 1).mpr this
    refine h.congr fun n => ?_
    push_cast; rw [one_div]
  have h2 : Summable fun n : ℕ => (1 : ℝ) / (1 + (n : ℝ) ^ 2) := by
    have h0 : Summable fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
      have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      exact this.congr fun n => by push_cast; rfl
    refine (h0.mul_left 2).of_nonneg_of_le (fun n => by positivity) fun n => ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hsum : Summable fun n : ℕ => |L₀| * ((1 : ℝ) / (1 + (n : ℝ) ^ 2)) +
      4 * ((1 : ℝ) / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) := (h2.mul_left _).add (h1.mul_left _)
  refine Summable.of_norm_bounded hsum fun n => ?_
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlog0 : 0 ≤ Real.log (2 + n) := Real.log_nonneg (by linarith)
  have hlog : Real.log (2 + n) ≤ 2 * Real.sqrt (2 + n) := by
    have := Real.log_le_rpow_div (show (0 : ℝ) ≤ 2 + n by linarith) (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at this
    have e : Real.sqrt (2 + n) / (1 / 2) = 2 * Real.sqrt (2 + n) := by ring
    linarith
  have hsq : Real.sqrt (2 + n) ≤ Real.sqrt 2 * Real.sqrt (n + 1) := by
    rw [← Real.sqrt_mul (by norm_num)]; apply Real.sqrt_le_sqrt; linarith
  have hden : ((n : ℝ) + 1) ^ 2 ≤ 2 * (1 + (n : ℝ) ^ 2) := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hpos : 0 < 4 * (1 + (n : ℝ) ^ 2) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have hrp : ((n : ℝ) + 1) ^ (3 / 2 : ℝ) = (n + 1) * Real.sqrt (n + 1) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hrp]
  have hs1 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hss : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = n + 1 :=
    Real.mul_self_sqrt (by positivity)
  have h2' : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have key : |L₀ + Real.log (2 + n)| ≤ |L₀| + 2 * (3 / 2) * Real.sqrt (n + 1) := by
    calc |L₀ + Real.log (2 + n)| ≤ |L₀| + |Real.log (2 + n)| := abs_add_le _ _
      _ = |L₀| + Real.log (2 + n) := by rw [abs_of_nonneg hlog0]
      _ ≤ |L₀| + 2 * (Real.sqrt 2 * Real.sqrt (n + 1)) := by linarith
      _ ≤ |L₀| + 2 * (3 / 2) * Real.sqrt (n + 1) := by nlinarith
  refine key.trans ?_
  rw [add_mul]
  apply add_le_add
  · rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [abs_nonneg L₀]
  · rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [hss, hs1]

set_option maxHeartbeats 4000000 in
/-- **Theorem 4.1 (windowed quasi-analyticity).** Let `σ(α) = ∞` (through the convergent
denominators `q_k`), `f ≠ 0` in `L^p`, and `φ ∈ L¹(𝕋)` vanish a.e. on the open arc
`c₀ + {b < |θ| ≤ 1/2}` (`b < 1/2`). If `|φ̂(n)| ‖T̃ⁿ f‖ ≤ C` for all `n ∈ ℤ` (with
`0 · ∞ = 0` for missing backward iterates), then `φ = 0` a.e. -/
theorem windowed_quasianalytic {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (α : ℝ)
    (q : ℕ → ℕ) (a : ℕ → ℤ) (hq2 : ∀ k, 2 ≤ q k) (hmono : ∀ k, q k ≤ q (k + 1))
    (hgrow : ∀ k, 2 * q k ≤ q (k + 2)) (hcop : ∀ k, Int.gcd (a k) (q k) = 1)
    (happ : ∀ k, |(q k : ℝ) * α - a k| < 1 / q (k + 1))
    (hσ : ¬ Summable fun k => Real.log (q k) * Real.log (q (k + 1)) / q k)
    (f : Lp ℂ p (volume : Measure Circ)) (hf : f ≠ 0)
    (φ : Circ → ℂ) (hφ : Integrable φ) (c₀ b : ℝ) (hb0 : 0 ≤ b) (hb : b < 1 / 2)
    (hvan : ∀ᵐ θ ∂((volume : Measure ℝ).restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))),
      b < |θ| → φ ((c₀ : Circ) + θ) = 0)
    (C : ℝ)
    (hfwd : ∀ n : ℕ, ENNReal.ofReal ‖coef φ n‖ * eLpNorm ((tBish α)^[n] f) p volume ≤
      ENNReal.ofReal C)
    (hbwd : ∀ n : ℕ, ENNReal.ofReal ‖coef φ (-n)‖ * bwdNorm α n f ≤ ENNReal.ofReal C) :
    φ =ᵐ[volume] 0 := by
  classical
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hfwd' : ∀ n : ℕ, ENNReal.ofReal ‖coef φ n‖ * eLpNorm ((tBish α)^[n] f) p volume ≤
      ENNReal.ofReal C' := fun n => (hfwd n).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hbwd' : ∀ n : ℕ, ENNReal.ofReal ‖coef φ (-n)‖ * bwdNorm α n f ≤ ENNReal.ofReal C' :=
    fun n => (hbwd n).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  set ψ := psiOf φ (c₀ : Circ)
  have hψI : IntegrableOn ψ (Set.Icc (-b) b) :=
    (integrableOn_psiOf φ hφ _).mono_set fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  set Φ := Phi ψ b
  have hnorm : ∀ m : ℤ, ‖coef φ m‖ = ‖Φ m‖ := by
    intro m
    rw [coef_eq φ hφ c₀ b hb0 hb hvan m, norm_mul, Complex.norm_exp]
    have : (-2 * π * I * (m : ℂ) * (c₀ : ℂ)).re = 0 := by simp
    rw [this, Real.exp_zero, one_mul]
  by_contra hne
  have hΦne : ∃ y : ℝ, Φ y ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (phi_ae_zero φ hφ c₀ b hb0 hb hvan (psi_ae_zero ψ b hψI h))
  obtain ⟨y₁, hy₁⟩ := hΦne
  have hΦd : Differentiable ℂ Φ := differentiable_Phi ψ b hψI
  have hzero : (volume : Measure ℝ) {x : ℝ | Φ x = 0} = 0 :=
    volume_real_zeros Φ hΦd ⟨y₁, hy₁⟩
  -- the log-integral bound
  set P := ∫ θ in Set.Icc (-b) b, ‖ψ θ‖
  have hP : 0 ≤ P := integral_nonneg fun θ => norm_nonneg _
  set G : ℂ → ℂ := fun z => Φ z * Complex.exp (2 * π * I * b * z)
  obtain ⟨z₀, hz₀im, hz₀ne⟩ : ∃ z₀ : ℂ, 0 < z₀.im ∧ Φ z₀ ≠ 0 := by
    by_contra h
    push Not at h
    have hev : Φ =ᶠ[𝓝 I] 0 := Filter.eventually_of_mem
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (show I ∈ {z : ℂ | (0 : ℝ) < z.im} by simp))
      fun z (hz : z ∈ {z : ℂ | (0 : ℝ) < z.im}) => h z hz
    have hA : AnalyticOnNhd ℂ Φ Set.univ := fun z _ => hΦd.analyticAt z
    exact hy₁ (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial hev
      trivial)
  have hLI : ∫⁻ x : ℝ, ENNReal.ofReal (max 0 (-Real.log ‖G x‖) / (1 + x ^ 2)) < ∞ :=
    LogInt.halfplane_log_integral G (max 1 P) (le_max_left _ _)
      (hΦd.mul (by fun_prop)).differentiableOn (hΦd.continuous.mul (by fun_prop)).continuousOn
      (fun z hz => (norm_Phi_mul_exp_le ψ b hψI z hz).trans (le_max_right _ _)) z₀ hz₀im
      (mul_ne_zero hz₀ne (Complex.exp_ne_zero _))
  have hGx : ∀ x : ℝ, ‖G x‖ = ‖Φ x‖ := by
    intro x
    simp only [G, norm_mul, Complex.norm_exp]
    have : (2 * π * I * (b : ℂ) * (x : ℂ)).re = 0 := by simp
    rw [this, Real.exp_zero, mul_one]
  set Lf : ℝ → ℝ := fun x => max 0 (-Real.log ‖Φ x‖)
  have hLf0 : ∀ x, 0 ≤ Lf x := fun x => le_max_left _ _
  have hLI' : ∫⁻ x : ℝ, ENNReal.ofReal (Lf x / (1 + x ^ 2)) < ∞ := by
    simpa only [hGx] using hLI
  -- Bishop data, as in Theorem 1.1(ii)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  set pr := p.toReal
  have hpr : 0 < pr := ENNReal.toReal_pos hp0 hp
  set N := ∫⁻ x, ‖f x‖ₑ ^ pr ∂(volume : Measure Circ)
  have hN : eLpNorm f p volume ^ pr = N := eLpNorm_rpow_eq hp _ (Lp.aestronglyMeasurable f)
  have hNtop : N ≠ ∞ := by
    rw [← hN]; exact ENNReal.rpow_ne_top_of_nonneg hpr.le (Lp.eLpNorm_ne_top f)
  have hN0 : N ≠ 0 := by
    rw [← hN]
    intro h
    rw [ENNReal.rpow_eq_zero_iff] at h
    rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
    · apply hf
      rw [← Lp.norm_eq_zero_iff (zero_lt_one.trans_le (Fact.out : 1 ≤ p)), Lp.norm_def, h1]; rfl
    · linarith
  obtain ⟨δ, hδ, hδs⟩ := exists_pos_setLIntegral_lt_of_measure_lt (μ := (volume : Measure Circ))
    hNtop (ε := N / 2) (by simp [hN0])
  obtain ⟨r, hr0, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  have hr : 0 < r := by simpa using hr1
  set ε := min (1 / 8) (r / 20)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε4 : ε < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε20 : 20 * ε ≤ r := by have := min_le_right (1 / 8 : ℝ) (r / 20); linarith
  have hSc : ∀ k, N / 2 ≤ ∫⁻ t in (Sexc (q k) ε)ᶜ, ‖f t‖ₑ ^ pr := by
    intro k
    have hvol : (volume : Measure Circ) (Sexc (q k) ε) < δ :=
      lt_of_le_of_lt ((volume_Sexc (q k) (hq2 k) ε hε).trans
        (ENNReal.ofReal_le_ofReal hε20)) hr2
    have h1 := hδs _ hvol
    have h2 := lintegral_add_compl (μ := (volume : Measure Circ)) (fun t => ‖f t‖ₑ ^ pr)
      (measurableSet_Sexc (q k) ε)
    by_contra hlt
    push Not at hlt
    have : N < N / 2 + N / 2 := by
      calc N = _ := h2.symm
        _ < N / 2 + N / 2 := ENNReal.add_lt_add h1 hlt
    rw [ENNReal.add_halves] at this
    exact lt_irrefl _ this
  set Nr := N.toReal
  have hNr : 0 < Nr := ENNReal.toReal_pos hN0 hNtop
  have hNe : N = ENNReal.ofReal Nr := (ENNReal.ofReal_toReal hNtop).symm
  -- signs and sample bounds
  have hQ : ∀ k, 0 < q (k + 1) := fun k => by linarith [hq2 (k + 1)]
  have hss := fun k => sign_split α (a k) (q k) (q (k + 1)) (hcop k) (hq2 k) (hQ k) (happ k)
    ε hε hε4 hp f N (hSc k)
  choose σb hσb using hss
  set sg : ℕ → ℝ := fun k => if σb k then 1 else -1
  have hsg : ∀ k, sg k = 1 ∨ sg k = -1 := fun k => by
    simp only [sg]; split_ifs <;> simp
  set K := C' * (Nr / 4) ^ (-(1 / pr))
  have hK : 0 ≤ K := mul_nonneg hC' (Real.rpow_nonneg (by positivity) _)
  set η : ℕ → ℝ := fun k => ε * Real.log (q k) / q k
  set A : ℕ → ℝ := fun k => (q k : ℝ) ^ 2 * Real.log (q k) / ε ^ 2
  set B : ℕ → ℝ := fun k => ε ^ 2 * q (k + 1) / q k
  have hL2 := Real.log_two_gt_d9
  have hq2' : ∀ k, (2 : ℝ) ≤ q k := fun k => by exact_mod_cast hq2 k
  have hlogq : ∀ k, Real.log 2 ≤ Real.log (q k) := fun k =>
    Real.log_le_log (by norm_num) (hq2' k)
  have hA1 : ∀ k, 1 ≤ A k := by
    intro k
    simp only [A]
    rw [le_div_iff₀ (by positivity)]
    have hε2 : ε ^ 2 < 1 := by nlinarith
    nlinarith [hq2' k, hlogq k]
  have hη0 : ∀ k, 0 < η k := fun k => by
    have hl : 0 < Real.log (q k) := by linarith [hlogq k]
    exact div_pos (mul_pos hε hl) (by linarith [hq2' k])
  have hsamp : ∀ k (m : ℤ), A k ≤ sg k * m → sg k * m ≤ B k →
      ‖Φ m‖ ≤ K * Real.exp (-η k * |(m : ℝ)|) := by
    intro k m h1 h2
    have hA0 := hA1 k
    by_cases hσk : σb k
    · have hs1 : sg k = 1 := by simp [sg, hσk]
      rw [hs1, one_mul] at h1 h2
      have hm0 : (0 : ℤ) ≤ m := by exact_mod_cast (show (0 : ℝ) ≤ m by linarith)
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
      push_cast at h1 h2 ⊢
      have h := hσb k n h2 h1
      rw [if_pos hσk, hNe] at h
      have hc := coef_small ‖coef φ n‖ (norm_nonneg _) _ pr (ε * n * Real.log (q k) / q k) Nr C'
        hpr hNr hC' h (by exact_mod_cast hfwd' n)
      rw [hnorm] at hc
      push_cast at hc
      refine hc.trans (le_of_eq ?_)
      rw [abs_of_nonneg (Nat.cast_nonneg n)]
      congr 2; simp only [η]; ring
    · have hs1 : sg k = -1 := by simp [sg, hσk]
      rw [hs1, neg_one_mul] at h1 h2
      have hm0 : (0 : ℤ) ≤ -m := by exact_mod_cast (show (0 : ℝ) ≤ -(m : ℝ) by linarith)
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hm0
      have hm : m = -(n : ℤ) := by omega
      subst hm
      push_cast at h1 h2 ⊢
      rw [neg_neg] at h1 h2
      have h := hσb k n h2 h1
      rw [if_neg hσk, hNe] at h
      have hc := coef_small ‖coef φ (-(n : ℤ))‖ (norm_nonneg _) _ pr (ε * n * Real.log (q k) / q k)
        Nr C' hpr hNr hC' h (hbwd' n)
      rw [hnorm] at hc
      push_cast at hc
      refine hc.trans (le_of_eq ?_)
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
      congr 2; simp only [η]; ring
  -- `η_k` is eventually small
  set d := 1 / 2 - b
  have hd : 0 < d := by simp only [d]; linarith
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, ∀ k ≥ k₀, η k ≤ π * d / 8 := by
    have hq1 : ∀ k, (1 : ℝ) ≤ (q k : ℝ) := fun k => by linarith [hq2' k]
    have hgrow' : ∀ k, 2 * (q k : ℝ) ≤ (q (k + 2) : ℝ) := fun k => by exact_mod_cast hgrow k
    have hge := fun k => q_ge_geom (q := fun k => (q k : ℝ)) hq1 hgrow' k
    have ht : Tendsto (fun k : ℕ => Real.sqrt 2 ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by
        rw [show (1:ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    set T := (16 * ε / (π * d)) ^ 2 + 1
    obtain ⟨k₀, hk⟩ := eventually_atTop.mp (tendsto_atTop.mp ht (2 * T))
    refine ⟨k₀, fun k hk' => ?_⟩
    have hqT : T ≤ q k := by have := hk k hk'; have := hge k; linarith
    have hT1 : 1 ≤ T := by simp only [T]; nlinarith [sq_nonneg (16 * ε / (π * d))]
    have hqpos : (0 : ℝ) < q k := by linarith
    have hlog : Real.log (q k) ≤ 2 * Real.sqrt (q k) := by
      have := Real.log_le_rpow_div hqpos.le (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [← Real.sqrt_eq_rpow] at this
      have e : Real.sqrt (q k) / (1 / 2) = 2 * Real.sqrt (q k) := by ring
      linarith
    have hsq : Real.sqrt T ≤ Real.sqrt (q k) := Real.sqrt_le_sqrt hqT
    have hsT : 16 * ε / (π * d) ≤ Real.sqrt T := by
      rw [Real.le_sqrt (by positivity) (by positivity)]; simp only [T]; linarith
    have hsqk : 0 < Real.sqrt (q k) := Real.sqrt_pos.mpr hqpos
    have hsqq : Real.sqrt (q k) * Real.sqrt (q k) = q k := Real.mul_self_sqrt hqpos.le
    simp only [η]
    rw [div_le_div_iff₀ hqpos (by norm_num)]
    have h16 : 16 * ε ≤ π * d * Real.sqrt (q k) := by
      have := (div_le_iff₀ (by positivity : (0:ℝ) < π * d)).mp (hsT.trans hsq)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hlog hε.le]
  -- the window integrals
  set Fx : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal ((Lf x + Lf (-x)) / (1 + x ^ 2))
  have hcΦ : Continuous fun x : ℝ => Φ x := hΦd.continuous.comp Complex.continuous_ofReal
  have hLfm : Measurable Lf :=
    measurable_const.max (Real.measurable_log.comp hcΦ.measurable.norm).neg
  have hFint : ∫⁻ x, Fx x < ∞ := by
    have h1 : ∀ x, Fx x ≤ ENNReal.ofReal (Lf x / (1 + x ^ 2)) +
        ENNReal.ofReal (Lf (-x) / (1 + (-x) ^ 2)) := by
      intro x; simp only [Fx]; rw [neg_sq, add_div]; exact ENNReal.ofReal_add_le
    have h2 : ∫⁻ x, ENNReal.ofReal (Lf (-x) / (1 + (-x) ^ 2)) =
        ∫⁻ x, ENNReal.ofReal (Lf x / (1 + x ^ 2)) :=
      lintegral_neg_eq_self (fun x => ENNReal.ofReal (Lf x / (1 + x ^ 2)))
    have hm1 : AEMeasurable fun x : ℝ => ENNReal.ofReal (Lf x / (1 + x ^ 2)) :=
      (hLfm.div (by fun_prop)).ennreal_ofReal.aemeasurable
    calc ∫⁻ x, Fx x ≤ ∫⁻ x, (ENNReal.ofReal (Lf x / (1 + x ^ 2)) +
          ENNReal.ofReal (Lf (-x) / (1 + (-x) ^ 2))) := lintegral_mono h1
      _ = (∫⁻ x, ENNReal.ofReal (Lf x / (1 + x ^ 2))) +
          ∫⁻ x, ENNReal.ofReal (Lf (-x) / (1 + (-x) ^ 2)) := lintegral_add_left' hm1 _
      _ < ∞ := by rw [h2]; exact ENNReal.add_lt_top.mpr ⟨hLI', hLI'⟩
  set bb : ℕ → ℝ := fun n => (∫⁻ x in Set.Ico (n : ℝ) (n + 1), Fx x).toReal
  have hdisjI : Pairwise fun i j : ℕ => Disjoint (Set.Ico (i : ℝ) (i + 1)) (Set.Ico (j : ℝ) (j + 1)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
    apply hij
    have a1 : (i : ℝ) < j + 1 := by linarith
    have a2 : (j : ℝ) < i + 1 := by linarith
    have b1 : i < j + 1 := by exact_mod_cast a1
    have b2 : j < i + 1 := by exact_mod_cast a2
    omega
  have hbsum : Summable bb := by
    refine ENNReal.summable_toReal ?_
    rw [← lintegral_iUnion (fun n => measurableSet_Ico) hdisjI]
    exact ne_top_of_le_ne_top hFint.ne (setLIntegral_le_lintegral _ _)
  have hbb0 : ∀ n, 0 ≤ bb n := fun n => ENNReal.toReal_nonneg
  -- the constant `C₂`
  have hθ := theta0_nonneg
  set C₂ := (K * theta0 + P * theta0 * Real.sqrt 2) / Real.sqrt d + 2 * Real.sqrt 2 * P + 1
  have hC₂ : 1 ≤ C₂ := by
    have : 0 ≤ (K * theta0 + P * theta0 * Real.sqrt 2) / Real.sqrt d := by positivity
    have : 0 ≤ 2 * Real.sqrt 2 * P := by positivity
    simp only [C₂]; linarith
  have hlC₂ : 0 ≤ Real.log C₂ := Real.log_nonneg hC₂
  set E : ℕ → ℝ := fun n => (Real.log C₂ + Real.log (2 + n)) / (4 * (1 + (n : ℝ) ^ 2))
  have hEsum : Summable E := summable_log_err (Real.log C₂)
  set b' : ℕ → ℝ := fun n => bb n + E n
  have hb'0 : ∀ n, 0 ≤ b' n := fun n => by
    have : 0 ≤ Real.log (2 + (n : ℝ)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    have : 0 ≤ E n := by simp only [E]; positivity
    linarith [hbb0 n]
  have hb'sum : Summable b' := hbsum.add hEsum
  -- a.e. nonvanishing of `Φ(±x)`
  have hnz : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ᵐ x : ℝ ∂volume, Φ ((s * x : ℝ) : ℂ) ≠ 0 := by
    intro s hs
    have hZ : ∀ᵐ x : ℝ ∂volume, Φ (x : ℂ) ≠ 0 := by
      rw [ae_iff]; simpa using hzero
    rcases hs with rfl | rfl
    · simpa using hZ
    · have := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hZ
      filter_upwards [this] with x hx
      simpa using hx
  -- window lower bound
  have hwin : ∀ (k n : ℕ), ((fun k => q (k + k₀)) k : ℝ) ^ 2 *
      Real.log ((fun k => q (k + k₀)) k) / (ε / 8) ^ 2 ≤ n →
      (n : ℝ) ≤ (ε / 8) ^ 2 * (fun k => q (k + k₀)) (k + 1) / (fun k => q (k + k₀)) k →
      ((ε / 8) * n * Real.log ((fun k => q (k + k₀)) k) / (fun k => q (k + k₀)) k - 0) /
        (1 + (n : ℝ) ^ 2) ≤ b' n := by
    intro k n hn1 hn2
    simp only at hn1 hn2 ⊢
    set j := k + k₀
    have hj : k₀ ≤ j := by omega
    rw [show k + 1 + k₀ = j + 1 by omega] at hn2
    have hqj : (0 : ℝ) < q j := by linarith [hq2' j]
    have hnA : 64 * A j ≤ n := by
      refine le_trans (le_of_eq ?_) hn1
      simp only [A]; field_simp; ring
    have hnB : (n : ℝ) ≤ B j / 64 := by
      refine hn2.trans (le_of_eq ?_)
      simp only [B]; field_simp; ring
    have hAj := hA1 j
    have hn1' : (1 : ℝ) ≤ n := by linarith
    have hwinx : ∀ x ∈ Set.Ico (n : ℝ) (n + 1), 2 * A j ≤ x ∧ x ≤ B j / 2 := by
      intro x hx
      constructor
      · linarith [hx.1]
      · have : 64 * 64 ≤ B j := by nlinarith
        linarith [hx.2]
    set g := η j * n / 2 - Real.log C₂ - Real.log (2 + n)
    have hpt : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Ico (n : ℝ) (n + 1))),
        g ≤ Lf x + Lf (-x) := by
      filter_upwards [ae_restrict_of_ae (hnz (sg j) (hsg j)), ae_restrict_mem measurableSet_Ico]
        with x hx hxI
      obtain ⟨hx1, hx2⟩ := hwinx x hxI
      have hx0 : 0 < x := by linarith
      set y := sg j * x
      have hsy : sg j * y = x := by
        simp only [y]; rcases hsg j with h | h <;> rw [h] <;> ring
      have hya : |y| = x := by
        simp only [y]; rcases hsg j with h | h <;> rw [h] <;> simp [abs_of_pos hx0]
      have hb := Phi_window_bound ψ b hψI hb0 hb K (η j) hK (hη0 j) (hk₀ j hj) (A j) (B j) (sg j)
        (hsg j) (hA1 j) (hsamp j) y (by rw [hsy]; exact hx1) (by rw [hsy]; exact hx2)
      rw [hya] at hb
      have hsx : Real.sqrt x ≤ 1 + x := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
      have e1 : Real.sqrt (x / (1 / 2 - b)) = Real.sqrt x / Real.sqrt d := Real.sqrt_div' _ hd.le
      have e2 : Real.sqrt (2 * x / (1 / 2 - b)) = Real.sqrt 2 * Real.sqrt x / Real.sqrt d := by
        rw [Real.sqrt_div' _ hd.le, Real.sqrt_mul (by norm_num)]
      have hC1 : K * theta0 * Real.sqrt (x / (1 / 2 - b)) +
          P * theta0 * Real.sqrt (2 * x / (1 / 2 - b)) + 2 * (Real.sqrt 2 * P) ≤ C₂ * (1 + x) := by
        rw [e1, e2]
        have t1 : K * theta0 * (Real.sqrt x / Real.sqrt d) ≤ K * theta0 * ((1 + x) / Real.sqrt d) := by
          gcongr
        have t2 : P * theta0 * (Real.sqrt 2 * Real.sqrt x / Real.sqrt d) ≤
            P * theta0 * Real.sqrt 2 * ((1 + x) / Real.sqrt d) := by
          rw [show P * theta0 * (Real.sqrt 2 * Real.sqrt x / Real.sqrt d) =
            P * theta0 * Real.sqrt 2 * (Real.sqrt x / Real.sqrt d) by ring]
          gcongr
        have t3 : 2 * (Real.sqrt 2 * P) ≤ 2 * Real.sqrt 2 * P * (1 + x) := by
          have : 0 ≤ 2 * Real.sqrt 2 * P := by positivity
          nlinarith
        have e3 : C₂ * (1 + x) = (K * theta0 + P * theta0 * Real.sqrt 2) * ((1 + x) / Real.sqrt d) +
            2 * Real.sqrt 2 * P * (1 + x) + (1 + x) := by
          simp only [C₂]; field_simp
        rw [e3]; nlinarith
      have hΦy : ‖Φ y‖ ≤ C₂ * (1 + x) * Real.exp (-η j * x / 2) :=
        hb.trans (mul_le_mul_of_nonneg_right hC1 (Real.exp_pos _).le)
      have hyne : Φ y ≠ 0 := by simpa [y] using hx
      have hlog : Real.log ‖Φ y‖ ≤ Real.log C₂ + Real.log (1 + x) - η j * x / 2 := by
        have := Real.log_le_log (norm_pos_iff.mpr hyne) hΦy
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity)
          (by positivity), Real.log_exp] at this
        linarith
      have hLy : g ≤ Lf y := by
        have h1 : Real.log (1 + x) ≤ Real.log (2 + n) :=
          Real.log_le_log (by positivity) (by linarith [hxI.2])
        have h2 : η j * n ≤ η j * x := mul_le_mul_of_nonneg_left hxI.1 (hη0 j).le
        simp only [Lf, g]
        refine le_trans ?_ (le_max_right _ _)
        linarith
      have hboth : Lf y ≤ Lf x + Lf (-x) := by
        rcases hsg j with h | h
        · have : y = x := by simp [y, h]
          rw [this]; linarith [hLf0 (-x)]
        · have : y = -x := by simp [y, h]
          rw [this]; linarith [hLf0 x]
      linarith
    -- integrate
    have hIco : (volume : Measure ℝ) (Set.Ico (n : ℝ) (n + 1)) = 1 := by
      rw [Real.volume_Ico]; simp
    have hlow : ENNReal.ofReal (g / (1 + ((n : ℝ) + 1) ^ 2)) ≤
        ∫⁻ x in Set.Ico (n : ℝ) (n + 1), Fx x := by
      calc ENNReal.ofReal (g / (1 + ((n : ℝ) + 1) ^ 2))
          = ∫⁻ x in Set.Ico (n : ℝ) (n + 1), ENNReal.ofReal (g / (1 + ((n : ℝ) + 1) ^ 2)) := by
            rw [setLIntegral_const, hIco, mul_one]
        _ ≤ ∫⁻ x in Set.Ico (n : ℝ) (n + 1), Fx x := by
            refine lintegral_mono_ae ?_
            filter_upwards [hpt, ae_restrict_mem measurableSet_Ico] with x hx hxI
            simp only [Fx]
            apply ENNReal.ofReal_le_ofReal
            by_cases hg : g ≤ 0
            · have : g / (1 + ((n : ℝ) + 1) ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hg
                (by positivity)
              exact this.trans (div_nonneg (add_nonneg (hLf0 x) (hLf0 (-x))) (by positivity))
            · push Not at hg
              have hx0 : 0 ≤ x := by linarith [hxI.1, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
              have hxx : x ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
                have := hxI.2; nlinarith
              calc g / (1 + ((n : ℝ) + 1) ^ 2) ≤ g / (1 + x ^ 2) :=
                    div_le_div_of_nonneg_left hg.le (by positivity) (by linarith)
                _ ≤ (Lf x + Lf (-x)) / (1 + x ^ 2) :=
                    div_le_div_of_nonneg_right hx (by positivity)
    have hfin : ∫⁻ x in Set.Ico (n : ℝ) (n + 1), Fx x ≠ ∞ :=
      ne_top_of_le_ne_top hFint.ne (setLIntegral_le_lintegral _ _)
    have hbbn : g / (1 + ((n : ℝ) + 1) ^ 2) ≤ bb n := by
      have := ENNReal.toReal_mono hfin hlow
      calc g / (1 + ((n : ℝ) + 1) ^ 2) ≤ max (g / (1 + ((n : ℝ) + 1) ^ 2)) 0 := le_max_left _ _
        _ = (ENNReal.ofReal (g / (1 + ((n : ℝ) + 1) ^ 2))).toReal :=
            ENNReal.toReal_ofReal'.symm
        _ ≤ bb n := this
    have hbb4 : g / (4 * (1 + (n : ℝ) ^ 2)) ≤ bb n := by
      by_cases hg : g ≤ 0
      · exact (div_nonpos_of_nonpos_of_nonneg hg (by positivity)).trans (hbb0 n)
      · push Not at hg
        refine le_trans ?_ hbbn
        apply div_le_div_of_nonneg_left hg.le (by positivity)
        nlinarith
    simp only [b', E]
    have e : (ε / 8 * n * Real.log (q j) / q j - 0) / (1 + (n : ℝ) ^ 2) =
        (g + (Real.log C₂ + Real.log (2 + n))) / (4 * (1 + (n : ℝ) ^ 2)) := by
      simp only [g, η]; field_simp; ring
    rw [e, add_div]
    linarith
  -- conclude
  have hσ' : ¬ Summable fun k => Real.log ((fun k => q (k + k₀)) k) *
      Real.log ((fun k => q (k + k₀)) (k + 1)) / (fun k => q (k + k₀)) k := by
    intro h
    apply hσ
    have h' : Summable fun k => Real.log (q (k + k₀)) * Real.log (q (k + k₀ + 1)) / q (k + k₀) :=
      h.congr fun k => by simp only [show k + 1 + k₀ = k + k₀ + 1 by omega]
    exact (summable_nat_add_iff k₀).mp h'
  exact divergence_core (fun k => q (k + k₀)) (fun k => hq2 _)
    (fun k => by simpa only [show k + 1 + k₀ = k + k₀ + 1 by omega] using hmono (k + k₀))
    (fun k => by simpa only [show k + 2 + k₀ = k + k₀ + 2 by omega] using hgrow (k + k₀))
    hσ' (ε / 8) (by positivity) (by linarith) b' hb'0 0 le_rfl hwin hb'sum

end MathFormal.Subspace.Windowed
