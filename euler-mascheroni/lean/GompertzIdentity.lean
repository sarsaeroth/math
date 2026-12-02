import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Challenge

/-!
# The bridge identity `γ + δ / e = Ein(1)`

Let `γ` be the Euler–Mascheroni constant and `δ = ∫₀^∞ e^{-x}/(1+x) dx` the Euler–Gompertz
constant. Every known unconditional "`γ` or `δ`" result (Aptekarev 2009, Rivoal 2012,
Hessami Pilehrood 2013) rests on the classical identity

  `γ + δ / e = Ein(1) = ∫₀¹ (1 - e^{-t}) / t dt = ∑_{n ≥ 1} (-1)^{n+1} / (n · n!)`.

We prove it here from Mathlib's `γ = -∫₀^∞ log t · e^{-t} dt`:

* `integral_log_mul_exp_neg_Ioc` : `∫₀¹ log t · e^{-t} dt = -Ein(1)`
  (FTC for `log t · (1 - e^{-t})`, which is continuous at `0`).
* `integral_log_mul_exp_neg_Ioi_one` : `∫₁^∞ log t · e^{-t} dt = E₁(1)`
  (FTC for `-log t · e^{-t}`).
* `eulerMascheroni_eq_ein_sub_e1` : `γ = Ein(1) - E₁(1)`.
* `e1One_eq` : `E₁(1) = δ / e` (translation `t = 1 + x`).
* `hasSum_einOne` : `Ein(1) = ∑_{n ≥ 0} (-1)^n / ((n+1) · (n+1)!)`.
* `eulerMascheroni_add_gompertz_div_exp` : `γ + δ / e = Ein(1)`.
* `hasSum_eulerMascheroni_add_gompertz_div_exp` : the series form.
-/

namespace EulerMascheroni

open Real MeasureTheory Set Filter Topology intervalIntegral

/-- `Ein(1) = ∫₀¹ (1 - e^{-t}) / t dt` (the entire exponential integral at `1`). -/
noncomputable def einOne : ℝ := ∫ t in (0 : ℝ)..1, (1 - exp (-t)) / t

/-- `E₁(1) = ∫₁^∞ e^{-t} / t dt` (the exponential integral `E₁` at `1`). -/
noncomputable def e1One : ℝ := ∫ t in Ioi (1 : ℝ), exp (-t) / t

/-! ### Elementary bounds and integrability -/

lemma one_sub_exp_neg_div_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ (1 - exp (-t)) / t := by
  apply div_nonneg _ ht.le
  have : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  linarith

lemma one_sub_exp_neg_div_le_one {t : ℝ} (ht : 0 < t) : (1 - exp (-t)) / t ≤ 1 := by
  rw [div_le_one ht]
  linarith [add_one_le_exp (-t)]

lemma intervalIntegrable_one_sub_exp_neg_div :
    IntervalIntegrable (fun t => (1 - exp (-t)) / t) volume 0 1 := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const ?_ ?_
  · exact (by fun_prop : Measurable fun t : ℝ => (1 - exp (-t)) / t).aestronglyMeasurable
  · rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (one_sub_exp_neg_div_nonneg ht.1)]
    exact one_sub_exp_neg_div_le_one ht.1

lemma intervalIntegrable_log_mul_exp_neg :
    IntervalIntegrable (fun t => log t * exp (-t)) volume 0 1 :=
  intervalIntegrable_log'.mul_continuousOn (by fun_prop)

lemma integrableOn_exp_neg_div_Ioi_one : IntegrableOn (fun t => exp (-t) / t) (Ioi 1) := by
  refine Integrable.mono' (g := fun t => exp (-1 * t)) (exp_neg_integrableOn_Ioi 1 one_pos) ?_ ?_
  · exact (by fun_prop : Measurable fun t : ℝ => exp (-t) / t).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (exp_pos _).le (by linarith)), neg_one_mul]
    exact div_le_self (exp_pos _).le ht.le

lemma integrableOn_log_mul_exp_neg_Ioi_one :
    IntegrableOn (fun t => log t * exp (-t)) (Ioi 1) := by
  have h2 : IntegrableOn (fun x : ℝ => exp (-x) * x ^ ((2 : ℝ) - 1)) (Ioi 0) :=
    GammaIntegral_convergent (by norm_num)
  have h2' : IntegrableOn (fun x : ℝ => exp (-x) * x) (Ioi 1) := by
    refine (h2.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun (fun x _ => ?_) measurableSet_Ioi
    norm_num
  refine Integrable.mono' h2' ?_ ?_
  · exact (by fun_prop : Measurable fun t : ℝ => log t * exp (-t)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (log_nonneg ht.le) (exp_pos _).le),
      mul_comm]
    exact mul_le_mul_of_nonneg_left (log_le_self (by linarith)) (exp_pos _).le

lemma integrableOn_log_mul_exp_neg_Ioi_zero :
    IntegrableOn (fun t => log t * exp (-t)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ integrableOn_log_mul_exp_neg_Ioi_one
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    intervalIntegrable_log_mul_exp_neg

/-! ### The piece on `[0, 1]` -/

/-- `log t · (1 - e^{-t})` is continuous (its value at `0` is `0` and it tends to `0` there). -/
lemma continuous_log_mul_one_sub_exp_neg :
    Continuous fun t : ℝ => log t * (1 - exp (-t)) := by
  set h : ℝ → ℝ := fun t => 1 - exp (-t) with hh
  have hd : Differentiable ℝ h := by fun_prop
  have key : (fun t : ℝ => log t * (1 - exp (-t))) = fun t => (t * log t) * dslope h 0 t := by
    funext t
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · rw [dslope_of_ne _ ht, slope_def_field]
      simp only [hh, neg_zero, exp_zero, sub_self, sub_zero]
      field_simp
  rw [key]
  refine continuous_mul_log.mul (continuous_iff_continuousAt.mpr fun t => ?_)
  rcases eq_or_ne t 0 with rfl | ht
  · exact (continuousAt_dslope_same).mpr (hd 0)
  · exact (continuousAt_dslope_of_ne ht).mpr (hd t).continuousAt

lemma integral_log_mul_exp_neg_zero_one :
    ∫ t in (0 : ℝ)..1, log t * exp (-t) = -einOne := by
  have hF : ∫ t in (0 : ℝ)..1, ((1 - exp (-t)) / t + log t * exp (-t)) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      continuous_log_mul_one_sub_exp_neg.continuousOn (fun t ht => ?_)
      (intervalIntegrable_one_sub_exp_neg_div.add intervalIntegrable_log_mul_exp_neg)]
    · simp
    · have ht0 : t ≠ 0 := ht.1.ne'
      have := (hasDerivAt_log ht0).mul ((hasDerivAt_neg t).exp.const_sub 1)
      convert this using 1
      field_simp
  rw [integral_add intervalIntegrable_one_sub_exp_neg_div intervalIntegrable_log_mul_exp_neg]
    at hF
  unfold einOne
  linarith

/-! ### The piece on `[1, ∞)` -/

lemma tendsto_log_mul_exp_neg_atTop :
    Tendsto (fun t : ℝ => log t * exp (-t)) atTop (𝓝 0) := by
  have h := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  simp only [pow_one] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 1] with t ht
    exact mul_nonneg (log_nonneg ht) (exp_pos _).le
  · filter_upwards [eventually_ge_atTop 1] with t ht
    exact mul_le_mul_of_nonneg_right (log_le_self (by linarith)) (exp_pos _).le

lemma integral_log_mul_exp_neg_Ioi_one :
    ∫ t in Ioi (1 : ℝ), log t * exp (-t) = e1One := by
  have hcont : ContinuousWithinAt (fun t : ℝ => -(log t * exp (-t))) (Ici 1) 1 :=
    (((continuousAt_log one_ne_zero).mul (by fun_prop)).neg).continuousWithinAt
  have hderiv : ∀ t ∈ Ioi (1 : ℝ), HasDerivAt (fun t : ℝ => -(log t * exp (-t)))
      (log t * exp (-t) - exp (-t) / t) t := by
    intro t (ht : 1 < t)
    have := ((hasDerivAt_log (by linarith : t ≠ 0)).mul (hasDerivAt_neg t).exp).neg
    convert this using 1
    field_simp
    ring
  have hint : IntegrableOn (fun t : ℝ => log t * exp (-t) - exp (-t) / t) (Ioi 1) :=
    integrableOn_log_mul_exp_neg_Ioi_one.sub integrableOn_exp_neg_div_Ioi_one
  have hF := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint
    tendsto_log_mul_exp_neg_atTop.neg
  rw [integral_sub integrableOn_log_mul_exp_neg_Ioi_one integrableOn_exp_neg_div_Ioi_one] at hF
  simp only [log_one, zero_mul, neg_zero, sub_zero] at hF
  unfold e1One
  linarith

/-! ### `γ = Ein(1) - E₁(1)` -/

theorem eulerMascheroni_eq_ein_sub_e1 : eulerMascheroniConstant = einOne - e1One := by
  have hIoc : IntegrableOn (fun t : ℝ => log t * exp (-t)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)).mp
      intervalIntegrable_log_mul_exp_neg
  have hsplit := setIntegral_union (f := fun t : ℝ => log t * exp (-t)) (μ := volume)
    Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc integrableOn_log_mul_exp_neg_Ioi_one
  rw [Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)] at hsplit
  have h01 : ∫ t in Ioc (0 : ℝ) 1, log t * exp (-t) = -einOne := by
    rw [← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    exact integral_log_mul_exp_neg_zero_one
  have hγ := eulerMascheroniConstant_eq_neg_integral_log
  rw [hsplit, h01, integral_log_mul_exp_neg_Ioi_one] at hγ
  linarith

/-! ### `E₁(1) = δ / e` -/

theorem gompertzConstant_eq_exp_mul_e1One : gompertzConstant = exp 1 * e1One := by
  have hpre : (fun x : ℝ => x + 1) ⁻¹' Ioi 1 = Ioi 0 := by
    ext x; simp
  have h := (measurePreserving_add_right (volume : Measure ℝ) 1).setIntegral_preimage_emb
    (measurableEmbedding_addRight 1) (fun t => exp (-t) / t) (Ioi 1)
  rw [hpre] at h
  unfold gompertzConstant e1One
  rw [← h, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  change exp (-x) / (1 + x) = exp 1 * (exp (-(x + 1)) / (x + 1))
  rw [neg_add, exp_add, add_comm x 1]
  have h1 : exp 1 * exp (-1) = 1 := by rw [← exp_add]; norm_num
  calc exp (-x) / (1 + x) = (exp 1 * exp (-1)) * (exp (-x) / (1 + x)) := by rw [h1, one_mul]
    _ = exp 1 * (exp (-x) * exp (-1) / (1 + x)) := by ring

theorem e1One_eq : e1One = gompertzConstant / exp 1 := by
  rw [gompertzConstant_eq_exp_mul_e1One]
  field_simp

/-! ### The bridge identity -/

/-- **Bridge identity.** `γ + δ / e = Ein(1) = ∫₀¹ (1 - e^{-t})/t dt`. -/
theorem eulerMascheroni_add_gompertz_div_exp :
    eulerMascheroniConstant + gompertzConstant / exp 1 = einOne := by
  rw [eulerMascheroni_eq_ein_sub_e1, e1One_eq]
  ring

/-! ### The series for `Ein(1)` -/

lemma hasSum_one_sub_exp_neg_div {t : ℝ} (ht : t ≠ 0) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n / (n + 1).factorial * t ^ n) ((1 - exp (-t)) / t) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (-t)
  rw [← Real.exp_eq_exp_ℝ, ← hasSum_nat_add_iff' 1] at h
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one] at h
  have h' := h.mul_left (-t⁻¹)
  convert h' using 1
  · funext n
    rw [neg_pow t (n + 1)]
    field_simp
    ring
  · field_simp
    ring

/-- **Series for `Ein(1)`.** `Ein(1) = ∑_{n ≥ 0} (-1)^n / ((n+1) · (n+1)!)`
`= ∑_{n ≥ 1} (-1)^{n+1} / (n · n!)`. -/
theorem hasSum_einOne :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1) * (n + 1).factorial)) einOne := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0)
    (b := 1) (F := fun (n : ℕ) (t : ℝ) => (-1 : ℝ) ^ n / (n + 1).factorial * t ^ n)
    (f := fun t => (1 - exp (-t)) / t)
    (fun n _ => 1 / (n + 1).factorial)
    (fun n => (by fun_prop : Continuous fun t : ℝ =>
      (-1 : ℝ) ^ n / (n + 1).factorial * t ^ n).aestronglyMeasurable)
    (fun n => ?_) ?_ ?_ ?_
  · unfold einOne
    convert h using 1
    funext n
    rw [intervalIntegral.integral_const_mul, integral_pow]
    field_simp
    ring
  · refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (n + 1).factorial),
      abs_of_pos (pow_pos ht.1 n)]
    calc 1 / ((n + 1).factorial : ℝ) * t ^ n ≤ 1 / ((n + 1).factorial : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ ht.1.le ht.2) (by positivity)
      _ = 1 / (n + 1).factorial := mul_one _
  · refine Eventually.of_forall fun t _ => ?_
    have := (Real.summable_pow_div_factorial 1).comp_injective (add_left_injective 1)
    simpa [Function.comp_def] using this
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact hasSum_one_sub_exp_neg_div ht.1.ne'

/-- **Bridge identity, series form.**
`γ + δ / e = ∑_{n ≥ 1} (-1)^{n+1} / (n · n!)` (indexed from `0` as `(-1)^n / ((n+1)(n+1)!)`). -/
theorem hasSum_eulerMascheroni_add_gompertz_div_exp :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1) * (n + 1).factorial))
      (eulerMascheroniConstant + gompertzConstant / exp 1) := by
  rw [eulerMascheroni_add_gompertz_div_exp]
  exact hasSum_einOne

/-- The same series indexed from `1` as written in the literature (the `n = 0` term is
`(-1)/(0 · 0!) = 0` in Lean's convention `x / 0 = 0`). -/
theorem hasSum_eulerMascheroni_add_gompertz_div_exp' :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / (n * n.factorial))
      (eulerMascheroniConstant + gompertzConstant / exp 1) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, div_zero,
    sub_zero]
  convert hasSum_eulerMascheroni_add_gompertz_div_exp using 2 with n
  push_cast
  ring_nf

/-! ### Basic facts about `δ` -/

lemma integrableOn_gompertz_integrand :
    IntegrableOn (fun x : ℝ => exp (-x) / (1 + x)) (Ioi 0) := by
  refine Integrable.mono' (g := fun t => exp (-1 * t)) (exp_neg_integrableOn_Ioi 0 one_pos) ?_ ?_
  · exact (by fun_prop : Measurable fun t : ℝ => exp (-t) / (1 + t)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (exp_pos _).le (by linarith)), neg_one_mul]
    exact div_le_self (exp_pos _).le (by linarith)

theorem gompertzConstant_pos : 0 < gompertzConstant := by
  unfold gompertzConstant
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ integrableOn_gompertz_integrand]
  · have : Function.support (fun x : ℝ => exp (-x) / (1 + x)) ∩ Ioi 0 = Ioi 0 := by
      refine inter_eq_right.mpr fun x (hx : 0 < x) => ?_
      exact (div_pos (exp_pos _) (by linarith)).ne'
    rw [this, Real.volume_Ioi]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact div_nonneg (exp_pos _).le (by linarith)

theorem gompertzConstant_lt_one : gompertzConstant < 1 := by
  have hint2 : IntegrableOn (fun x : ℝ => exp (-x) * x / (1 + x)) (Ioi 0) := by
    refine Integrable.mono' (g := fun t => exp (-1 * t)) (exp_neg_integrableOn_Ioi 0 one_pos) ?_ ?_
    · exact (by fun_prop : Measurable fun t : ℝ => exp (-t) * t / (1 + t)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (exp_pos _).le ht.le)
        (by linarith)), neg_one_mul, div_le_iff₀ (by linarith)]
      nlinarith [exp_pos (-t)]
  have hpos : 0 < ∫ x in Ioi (0 : ℝ), exp (-x) * x / (1 + x) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint2]
    · have : Function.support (fun x : ℝ => exp (-x) * x / (1 + x)) ∩ Ioi 0 = Ioi 0 := by
        refine inter_eq_right.mpr fun x (hx : 0 < x) => ?_
        exact (div_pos (mul_pos (exp_pos _) hx) (by linarith)).ne'
      rw [this, Real.volume_Ioi]
      simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      exact div_nonneg (mul_nonneg (exp_pos _).le ht.le) (by linarith)
  have hsum : ∫ x in Ioi (0 : ℝ), exp (-x) =
      gompertzConstant + ∫ x in Ioi (0 : ℝ), exp (-x) * x / (1 + x) := by
    rw [gompertzConstant, ← integral_add integrableOn_gompertz_integrand hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
    field_simp
  rw [integral_exp_neg_Ioi_zero] at hsum
  linarith

end EulerMascheroni
