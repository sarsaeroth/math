import MathFormal.Subspace.WindowedPhi
import MathFormal.Subspace.WindowedSampling
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Gaussian localisation of `Φ` and the sampling estimate

With `h(y) = Φ(y) e^{-πs(y-x)²}`, the sampling inequality yields

  `‖Φ(x)‖ ≤ ∑ₙ ‖Φ(n)‖ e^{-πs(n-x)²} + 2√2 ‖ψ‖₁ e^{-π d²/(2s)}`,  `d = 1/2 - b`.
-/

open MeasureTheory Filter Topology Real Complex FourierTransform
open scoped ENNReal

namespace MathFormal.Subspace.Windowed

/-- The Gaussian window `e^{-πs(y-x)²}`. -/
noncomputable def gk (s x y : ℝ) : ℝ := Real.exp (-π * s * (y - x) ^ 2)

theorem gk_pos (s x y : ℝ) : 0 < gk s x y := Real.exp_pos _

theorem gk_le_one (s x y : ℝ) (hs : 0 ≤ s) : gk s x y ≤ 1 := by
  unfold gk
  rw [Real.exp_le_one_iff]
  have : 0 ≤ π * s * (y - x) ^ 2 := by positivity
  linarith

theorem summable_gk (s x : ℝ) (hs : 0 < s) : Summable fun n : ℤ => gk s x n := by
  have h := (summable_jacobiTheta₂_term_iff (-(I * s * x)) (I * s)).mpr (by simp [hs])
  have h2 := h.norm.mul_left (Real.exp (-π * s * x ^ 2))
  refine h2.congr fun n => ?_
  rw [norm_jacobiTheta₂_term]
  simp only [gk, neg_im, mul_im, I_re, ofReal_re, zero_mul, I_im, one_mul, ofReal_im,
    mul_zero, sub_zero, zero_add, add_zero]
  rw [← Real.exp_add]; congr 1; ring

theorem integrable_gk (s x : ℝ) (hs : 0 < s) : Integrable fun y : ℝ => gk s x y := by
  have h := (integrable_exp_neg_mul_sq (show 0 < π * s by positivity)).comp_sub_right x
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp [gk]

theorem integral_gk (s x : ℝ) (hs : 0 < s) : ∫ y : ℝ, gk s x y = Real.sqrt (1 / s) := by
  have h1 := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun y : ℝ => Real.exp (-(π * s) * y ^ 2)) x
  calc ∫ y : ℝ, gk s x y = ∫ y : ℝ, (fun y : ℝ => Real.exp (-(π * s) * y ^ 2)) (y - x) := by
        congr 1; funext y; simp only [gk]; ring_nf
    _ = ∫ y : ℝ, Real.exp (-(π * s) * y ^ 2) := h1
    _ = Real.sqrt (π / (π * s)) := integral_gaussian _
    _ = Real.sqrt (1 / s) := by congr 1; field_simp

/-- The Fourier transform of the Gaussian window has modulus `s^{-1/2} e^{-πt²/s}`. -/
theorem gauss_ft_norm (s x t : ℝ) (hs : 0 < s) :
    ‖∫ y : ℝ, Complex.exp (↑(-2 * π * y * t) * I) * (gk s x y : ℂ)‖ =
      Real.sqrt (1 / s) * Real.exp (-π * t ^ 2 / s) := by
  have hF := congrFun (fourier_gaussian_pi (b := (s : ℂ)) (by simpa using hs)) t
  rw [fourier_real_eq_integral_exp_smul] at hF
  have htr := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun y : ℝ => Complex.exp (↑(-2 * π * y * t) * I) * (gk s x y : ℂ)) x
  rw [← htr]
  have e : ∀ v : ℝ, Complex.exp (↑(-2 * π * (v + x) * t) * I) * (gk s x (v + x) : ℂ) =
      Complex.exp (↑(-2 * π * x * t) * I) *
        (Complex.exp (↑(-2 * π * v * t) * I) • Complex.exp (-π * (s : ℂ) * v ^ 2)) := by
    intro v
    simp only [gk, add_sub_cancel_right, smul_eq_mul, Complex.ofReal_exp]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [e]
  rw [integral_const_mul, hF, norm_mul, norm_mul]
  have h1 : ‖Complex.exp (↑(-2 * π * x * t) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h2 : ‖(1 : ℂ) / (s : ℂ) ^ (1 / 2 : ℂ)‖ = Real.sqrt (1 / s) := by
    rw [norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hs]
    have : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
    rw [this, Real.sqrt_eq_rpow, Real.div_rpow zero_le_one hs.le, Real.one_rpow]
  have h3 : ‖Complex.exp (-π / (s : ℂ) * (t : ℂ) ^ 2)‖ = Real.exp (-π * t ^ 2 / s) := by
    rw [Complex.norm_exp]
    congr 1
    rw [show (-π / (s : ℂ) * (t : ℂ) ^ 2) = ((-π * t ^ 2 / s : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  rw [h1, h2, h3, one_mul]

/-- The localised function `h(y) = Φ(y) e^{-πs(y-x)²}`. -/
noncomputable def hloc (ψ : ℝ → ℂ) (b s x : ℝ) (y : ℝ) : ℂ := Phi ψ b y * (gk s x y : ℂ)

theorem norm_Phi_real_le (ψ : ℝ → ℂ) (b : ℝ) (hψ : IntegrableOn ψ (Set.Icc (-b) b)) (y : ℝ) :
    ‖Phi ψ b y‖ ≤ ∫ θ in Set.Icc (-b) b, ‖ψ θ‖ := by
  have := norm_Phi_le ψ b hψ y
  simpa using this

/-- **Bound on `𝓕 h`.** -/
theorem norm_fourier_hloc_le (ψ : ℝ → ℂ) (b s x : ℝ) (hψ : IntegrableOn ψ (Set.Icc (-b) b))
    (hs : 0 < s) (η : ℝ) :
    ‖𝓕 (hloc ψ b s x) η‖ ≤
      Real.sqrt (1 / s) * ∫ θ in Set.Icc (-b) b, ‖ψ θ‖ * Real.exp (-π * (θ + η) ^ 2 / s) := by
  set μ := (volume : Measure ℝ).restrict (Set.Icc (-b) b)
  rw [fourier_real_eq_integral_exp_smul]
  set K : ℝ → ℝ → ℂ := fun y θ =>
    ψ θ * (Complex.exp (↑(-2 * π * y * (θ + η)) * I) * (gk s x y : ℂ))
  have hK : ∀ y, Complex.exp (↑(-2 * π * y * η) * I) • hloc ψ b s x y = ∫ θ, K y θ ∂μ := by
    intro y
    simp only [hloc, Phi, smul_eq_mul, K]
    rw [← integral_mul_const, ← integral_const_mul]
    congr 1; funext θ
    have : Complex.exp (-2 * π * I * (y : ℂ) * θ) * Complex.exp (↑(-2 * π * y * η) * I) =
        Complex.exp (↑(-2 * π * y * (θ + η)) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← this]; ring
  simp_rw [hK]
  have hint : Integrable (Function.uncurry K) ((volume : Measure ℝ).prod μ) := by
    have h1 : Integrable (fun p : ℝ × ℝ => (gk s x p.1 : ℝ) * ‖ψ p.2‖)
        ((volume : Measure ℝ).prod μ) :=
      (integrable_gk s x hs).mul_prod hψ.norm
    refine h1.mono' ?_ (Eventually.of_forall fun p => ?_)
    · have hc : Continuous fun p : ℝ × ℝ =>
          Complex.exp (↑(-2 * π * p.1 * (p.2 + η)) * I) * (gk s x p.1 : ℂ) := by
        unfold gk; fun_prop
      exact (hψ.aestronglyMeasurable.comp_snd (μ := (volume : Measure ℝ))).mul
        hc.aestronglyMeasurable
    · simp only [K, Function.uncurry, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gk_pos s x p.1)]
      exact le_of_eq (by ring)
  rw [integral_integral_swap hint]
  have hinner : ∀ θ, ‖∫ y, K y θ‖ = ‖ψ θ‖ * (Real.sqrt (1 / s) * Real.exp (-π * (θ + η) ^ 2 / s)) := by
    intro θ
    simp only [K]
    rw [integral_const_mul, norm_mul, gauss_ft_norm s x (θ + η) hs]
  calc ‖∫ θ, ∫ y, K y θ ∂volume ∂μ‖ ≤ ∫ θ, ‖∫ y, K y θ‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ θ, Real.sqrt (1 / s) * (‖ψ θ‖ * Real.exp (-π * (θ + η) ^ 2 / s)) ∂μ := by
        congr 1; funext θ; rw [hinner]; ring
    _ = _ := integral_const_mul _ _

section Sampling

variable (ψ : ℝ → ℂ) (b s x : ℝ) (hψ : IntegrableOn ψ (Set.Icc (-b) b)) (hs : 0 < s)

/-- The majorant of `‖𝓕 h‖`. -/
noncomputable def Fmaj (η : ℝ) : ℝ :=
  Real.sqrt (1 / s) * ∫ θ in Set.Icc (-b) b, ‖ψ θ‖ * Real.exp (-π * (θ + η) ^ 2 / s)

include hψ hs in
theorem integrable_gauss_prod :
    Integrable (fun p : ℝ × ℝ => ‖ψ p.1‖ * Real.exp (-π * (p.1 + p.2) ^ 2 / s))
      (((volume : Measure ℝ).restrict (Set.Icc (-b) b)).prod volume) := by
  have hg : ∀ θ : ℝ, Integrable (fun η : ℝ => Real.exp (-π * (θ + η) ^ 2 / s)) := by
    intro θ
    have h := (integrable_exp_neg_mul_sq (show 0 < π / s by positivity)).comp_add_left θ
    refine h.congr (Eventually.of_forall fun η => ?_)
    simp only; congr 1; ring
  have hgi : ∀ θ : ℝ, ∫ η : ℝ, Real.exp (-π * (θ + η) ^ 2 / s) = Real.sqrt s := by
    intro θ
    have h1 := integral_add_left_eq_self (μ := (volume : Measure ℝ))
      (fun η : ℝ => Real.exp (-(π / s) * η ^ 2)) θ
    calc ∫ η : ℝ, Real.exp (-π * (θ + η) ^ 2 / s)
        = ∫ η : ℝ, (fun η : ℝ => Real.exp (-(π / s) * η ^ 2)) (θ + η) := by
          congr 1; funext η; simp only; congr 1; ring
      _ = ∫ η : ℝ, Real.exp (-(π / s) * η ^ 2) := h1
      _ = Real.sqrt (π / (π / s)) := integral_gaussian _
      _ = Real.sqrt s := by congr 1; field_simp
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => ‖ψ p.1‖ * Real.exp (-π * (p.1 + p.2) ^ 2 / s))
      (((volume : Measure ℝ).restrict (Set.Icc (-b) b)).prod volume) :=
    (hψ.norm.aestronglyMeasurable.comp_fst).mul (Continuous.aestronglyMeasurable (by fun_prop))
  refine (integrable_prod_iff hmeas).mpr ⟨Eventually.of_forall fun θ => ?_, ?_⟩
  · show Integrable (fun η : ℝ => ‖ψ θ‖ * Real.exp (-π * (θ + η) ^ 2 / s)) volume
    exact (hg θ).const_mul _
  · show Integrable (fun θ : ℝ => ∫ η : ℝ, ‖‖ψ θ‖ * Real.exp (-π * (θ + η) ^ 2 / s)‖)
      ((volume : Measure ℝ).restrict (Set.Icc (-b) b))
    refine (hψ.norm.mul_const (Real.sqrt s)).congr (Eventually.of_forall fun θ => ?_)
    have e : ∀ η : ℝ, ‖‖ψ θ‖ * Real.exp (-π * (θ + η) ^ 2 / s)‖ =
        ‖ψ θ‖ * Real.exp (-π * (θ + η) ^ 2 / s) := fun η => by
      rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    show ‖ψ θ‖ * Real.sqrt s = ∫ η : ℝ, ‖‖ψ θ‖ * Real.exp (-π * (θ + η) ^ 2 / s)‖
    simp_rw [e]
    rw [integral_const_mul, hgi]

include hψ hs in
theorem integrable_Fmaj : Integrable (Fmaj ψ b s) := by
  have h := (integrable_gauss_prod ψ b s hψ hs).integral_prod_right
  exact h.const_mul _

include hψ hs in
theorem integrable_hloc : Integrable (hloc ψ b s x) := by
  set P := ∫ θ in Set.Icc (-b) b, ‖ψ θ‖
  refine ((integrable_gk s x hs).mul_const P).mono' ?_ (Eventually.of_forall fun y => ?_)
  · have hc : Continuous fun y : ℝ => Phi ψ b y :=
      (differentiable_Phi ψ b hψ).continuous.comp Complex.continuous_ofReal
    exact (hc.mul (Complex.continuous_ofReal.comp (by unfold gk; fun_prop))).aestronglyMeasurable
  · simp only [hloc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gk_pos s x y)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_Phi_real_le ψ b hψ y) (gk_pos s x y).le

theorem continuous_hloc (hψ : IntegrableOn ψ (Set.Icc (-b) b)) : Continuous (hloc ψ b s x) :=
  ((differentiable_Phi ψ b hψ).continuous.comp Complex.continuous_ofReal).mul
    (Complex.continuous_ofReal.comp (by unfold gk; fun_prop))

include hψ hs in
theorem integrable_fourier_hloc : Integrable (𝓕 (hloc ψ b s x)) := by
  refine (integrable_Fmaj ψ b s hψ hs).mono'
    (continuous_fourier_of_integrable _ (integrable_hloc ψ b s x hψ hs)).aestronglyMeasurable
    (Eventually.of_forall fun η => norm_fourier_hloc_le ψ b s x hψ hs η)

include hψ hs in
theorem summable_hloc : Summable fun n : ℤ => ‖hloc ψ b s x n‖ := by
  refine ((summable_gk s x hs).mul_left (∫ θ in Set.Icc (-b) b, ‖ψ θ‖)).of_nonneg_of_le
    (fun n => norm_nonneg _) fun n => ?_
  simp only [hloc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gk_pos s x n)]
  exact mul_le_mul_of_nonneg_right (norm_Phi_real_le ψ b hψ n) (gk_pos s x n).le

include hψ hs in
theorem fourier_hloc_isBigO (hb0 : 0 ≤ b) :
    (𝓕 (hloc ψ b s x)) =O[cocompact ℝ] (fun η : ℝ => |η| ^ (-2 : ℝ)) := by
  set P := ∫ θ in Set.Icc (-b) b, ‖ψ θ‖
  have hP : 0 ≤ P := integral_nonneg fun θ => norm_nonneg _
  refine Asymptotics.IsBigO.of_bound (Real.sqrt (1 / s) * P * (4 * s / π)) ?_
  rw [(hasBasis_cocompact).eventually_iff]
  refine ⟨Set.Icc (-(2 * b + 1)) (2 * b + 1), isCompact_Icc, fun η hη => ?_⟩
  have hη' : 2 * b + 1 < |η| := by
    by_contra h; push Not at h; exact hη (abs_le.mp h)
  have hη0 : 0 < |η| := by linarith
  have hη2 : 0 < η ^ 2 := by rw [← sq_abs]; positivity
  have hpt : ∀ θ ∈ Set.Icc (-b) b, ‖ψ θ‖ * Real.exp (-π * (θ + η) ^ 2 / s) ≤
      ‖ψ θ‖ * (4 * s / (π * η ^ 2)) := by
    intro θ hθ
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h1 : |η| / 2 ≤ |θ + η| := by
      have := abs_sub_abs_le_abs_sub η (-θ)
      rw [sub_neg_eq_add, add_comm] at this
      have : |θ| ≤ b := abs_le.mpr ⟨hθ.1, hθ.2⟩
      rw [abs_neg] at *; linarith
    have h2 : η ^ 2 / 4 ≤ (θ + η) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h1 2
      rw [div_pow, sq_abs, sq_abs] at this
      linarith
    have hu : 0 < π * η ^ 2 / (4 * s) := by positivity
    calc Real.exp (-π * (θ + η) ^ 2 / s) ≤ Real.exp (-(π * η ^ 2 / (4 * s))) := by
          apply Real.exp_le_exp.mpr
          have : π * η ^ 2 / (4 * s) ≤ π * (θ + η) ^ 2 / s := by
            rw [div_le_div_iff₀ (by positivity) hs]
            have := mul_le_mul_of_nonneg_left (show η ^ 2 ≤ 4 * (θ + η) ^ 2 by linarith)
              (le_of_lt (mul_pos Real.pi_pos hs))
            linarith
          linarith [show -π * (θ + η) ^ 2 / s = -(π * (θ + η) ^ 2 / s) by ring]
      _ ≤ 1 / (π * η ^ 2 / (4 * s)) := by
          rw [Real.exp_neg, ← one_div]
          apply one_div_le_one_div_of_le hu
          linarith [Real.add_one_le_exp (π * η ^ 2 / (4 * s))]
      _ = 4 * s / (π * η ^ 2) := by field_simp
  have hF := norm_fourier_hloc_le ψ b s x hψ hs η
  have hI : ∫ θ in Set.Icc (-b) b, ‖ψ θ‖ * Real.exp (-π * (θ + η) ^ 2 / s) ≤
      ∫ θ in Set.Icc (-b) b, ‖ψ θ‖ * (4 * s / (π * η ^ 2)) := by
    refine setIntegral_mono_on ?_ (hψ.norm.mul_const _) measurableSet_Icc hpt
    exact (hψ.norm.mul_const 1).mono' ((hψ.norm.aestronglyMeasurable).mul
      (Continuous.aestronglyMeasurable (by fun_prop))) (ae_restrict_of_forall_mem measurableSet_Icc
        fun θ _ => by
          rw [mul_one, norm_mul, norm_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          apply mul_le_of_le_one_right (norm_nonneg _)
          rw [Real.exp_le_one_iff]
          have : 0 ≤ π * (θ + η) ^ 2 / s := by positivity
          linarith [show -π * (θ + η) ^ 2 / s = -(π * (θ + η) ^ 2 / s) by ring])
  rw [integral_mul_const] at hI
  have hn : ‖|η| ^ (-2 : ℝ)‖ = 1 / η ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg (abs_nonneg _),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, one_div]
  rw [hn]
  calc ‖𝓕 (hloc ψ b s x) η‖ ≤ Real.sqrt (1 / s) * (P * (4 * s / (π * η ^ 2))) :=
        hF.trans (mul_le_mul_of_nonneg_left hI (Real.sqrt_nonneg _))
    _ = Real.sqrt (1 / s) * P * (4 * s / π) * (1 / η ^ 2) := by
        have : η ^ 2 ≠ 0 := hη2.ne'
        field_simp

theorem integral_gauss_shift (s θ : ℝ) (hs : 0 < s) :
    ∫ η : ℝ, Real.exp (-π * (θ + η) ^ 2 / s) = Real.sqrt s := by
  have h1 := integral_add_left_eq_self (μ := (volume : Measure ℝ))
    (fun η : ℝ => Real.exp (-(π / s) * η ^ 2)) θ
  calc ∫ η : ℝ, Real.exp (-π * (θ + η) ^ 2 / s)
      = ∫ η : ℝ, (fun η : ℝ => Real.exp (-(π / s) * η ^ 2)) (θ + η) := by
        congr 1; funext η; simp only; congr 1; ring
    _ = ∫ η : ℝ, Real.exp (-(π / s) * η ^ 2) := h1
    _ = Real.sqrt (π / (π / s)) := integral_gaussian _
    _ = Real.sqrt s := by congr 1; field_simp

include hψ hs in
theorem integral_Fmaj : ∫ η, Fmaj ψ b s η = ∫ θ in Set.Icc (-b) b, ‖ψ θ‖ := by
  unfold Fmaj
  rw [integral_const_mul]
  have hsw := integral_integral_swap
    (f := fun θ η => ‖ψ θ‖ * Real.exp (-π * (θ + η) ^ 2 / s)) (integrable_gauss_prod ψ b s hψ hs)
  rw [← hsw]
  have e : ∀ θ : ℝ, ∫ η : ℝ, ‖ψ θ‖ * Real.exp (-π * (θ + η) ^ 2 / s) = ‖ψ θ‖ * Real.sqrt s := by
    intro θ; rw [integral_const_mul, integral_gauss_shift s θ hs]
  simp_rw [e]
  rw [integral_mul_const]
  have e2 : Real.sqrt (1 / s) * Real.sqrt s = 1 := by
    rw [← Real.sqrt_mul (by positivity), one_div_mul_cancel hs.ne', Real.sqrt_one]
  calc Real.sqrt (1 / s) * ((∫ θ in Set.Icc (-b) b, ‖ψ θ‖) * Real.sqrt s)
      = (∫ θ in Set.Icc (-b) b, ‖ψ θ‖) * (Real.sqrt (1 / s) * Real.sqrt s) := by ring
    _ = ∫ θ in Set.Icc (-b) b, ‖ψ θ‖ := by rw [e2, mul_one]

include hψ in
theorem integrableOn_psi_gauss (c : ℝ) (hc : 0 < c) (η : ℝ) :
    IntegrableOn (fun θ => ‖ψ θ‖ * Real.exp (-π * (θ + η) ^ 2 / c)) (Set.Icc (-b) b) := by
  refine (hψ.norm.mul_const 1).mono' ((hψ.norm.aestronglyMeasurable).mul
    (Continuous.aestronglyMeasurable (by fun_prop))) (ae_restrict_of_forall_mem
      measurableSet_Icc fun θ _ => ?_)
  rw [mul_one, norm_mul, norm_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [Real.exp_le_one_iff]
  have : 0 ≤ π * (θ + η) ^ 2 / c := by positivity
  linarith [show -π * (θ + η) ^ 2 / c = -(π * (θ + η) ^ 2 / c) by ring]

include hψ hs in
/-- **Aliasing tail.** -/
theorem tail_fourier_hloc (hb0 : 0 ≤ b) (hb : b < 1 / 2) :
    ∫⁻ η in (cell 0)ᶜ, ‖𝓕 (hloc ψ b s x) η‖ₑ ≤
      ENNReal.ofReal (Real.sqrt 2 * (∫ θ in Set.Icc (-b) b, ‖ψ θ‖) *
        Real.exp (-π * (1 / 2 - b) ^ 2 / (2 * s))) := by
  set d := 1 / 2 - b
  set E := Real.exp (-π * d ^ 2 / (2 * s))
  have hs2 : 0 < 2 * s := by positivity
  have hpt : ∀ η ∈ (cell 0)ᶜ, ‖𝓕 (hloc ψ b s x) η‖ ≤ E * Real.sqrt 2 * Fmaj ψ b (2 * s) η := by
    intro η hη
    refine (norm_fourier_hloc_le ψ b s x hψ hs η).trans ?_
    have hmono : ∫ θ in Set.Icc (-b) b, ‖ψ θ‖ * Real.exp (-π * (θ + η) ^ 2 / s) ≤
        ∫ θ in Set.Icc (-b) b, E * (‖ψ θ‖ * Real.exp (-π * (θ + η) ^ 2 / (2 * s))) := by
      refine setIntegral_mono_on (integrableOn_psi_gauss ψ b hψ s hs η)
        ((integrableOn_psi_gauss ψ b hψ (2 * s) hs2 η).const_mul E) measurableSet_Icc
        fun θ hθ => ?_
      · have hd2 : d ^ 2 ≤ (θ + η) ^ 2 := by
          simp only [cell, Set.mem_compl_iff, Set.mem_Ioc, Int.cast_zero, zero_sub,
            zero_add, not_and_or, not_lt, not_le] at hη
          have hd : 0 ≤ d := by simp only [d]; linarith
          rcases hη with h | h
          · have : θ + η ≤ -d := by simp only [d]; linarith [hθ.2]
            nlinarith
          · have : d < θ + η := by simp only [d]; linarith [hθ.1]
            nlinarith
        rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        simp only [E]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : π * d ^ 2 / (2 * s) ≤ π * (θ + η) ^ 2 / (2 * s) := by gcongr
        have e1 : -π * (θ + η) ^ 2 / s = -(π * (θ + η) ^ 2 / (2 * s)) - π * (θ + η) ^ 2 / (2 * s) := by
          field_simp; ring
        rw [e1]
        have e2 : -π * d ^ 2 / (2 * s) + -π * (θ + η) ^ 2 / (2 * s) =
            -(π * d ^ 2 / (2 * s)) - π * (θ + η) ^ 2 / (2 * s) := by ring
        rw [e2]; linarith
    rw [integral_const_mul] at hmono
    unfold Fmaj
    have hsq : Real.sqrt (1 / s) = Real.sqrt 2 * Real.sqrt (1 / (2 * s)) := by
      rw [← Real.sqrt_mul (by norm_num)]; congr 1; field_simp
    calc Real.sqrt (1 / s) * ∫ θ in Set.Icc (-b) b, ‖ψ θ‖ * Real.exp (-π * (θ + η) ^ 2 / s)
        ≤ Real.sqrt (1 / s) * (E * ∫ θ in Set.Icc (-b) b,
            ‖ψ θ‖ * Real.exp (-π * (θ + η) ^ 2 / (2 * s))) :=
          mul_le_mul_of_nonneg_left hmono (Real.sqrt_nonneg _)
      _ = E * Real.sqrt 2 * (Real.sqrt (1 / (2 * s)) * ∫ θ in Set.Icc (-b) b,
            ‖ψ θ‖ * Real.exp (-π * (θ + η) ^ 2 / (2 * s))) := by rw [hsq]; ring
  have hFi := integrable_Fmaj ψ b (2 * s) hψ hs2
  have hE0 : 0 ≤ E * Real.sqrt 2 := by positivity
  calc ∫⁻ η in (cell 0)ᶜ, ‖𝓕 (hloc ψ b s x) η‖ₑ
      ≤ ∫⁻ η in (cell 0)ᶜ, ENNReal.ofReal (E * Real.sqrt 2 * Fmaj ψ b (2 * s) η) := by
        refine setLIntegral_mono' (measurableSet_Ioc.compl) fun η hη => ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hpt η hη)
    _ ≤ ∫⁻ η, ENNReal.ofReal (E * Real.sqrt 2 * Fmaj ψ b (2 * s) η) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ η, E * Real.sqrt 2 * Fmaj ψ b (2 * s) η) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hFi.const_mul _)]
        refine Eventually.of_forall fun η => mul_nonneg hE0 ?_
        unfold Fmaj
        exact mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun θ => by positivity)
    _ = ENNReal.ofReal (Real.sqrt 2 * (∫ θ in Set.Icc (-b) b, ‖ψ θ‖) * E) := by
        rw [integral_const_mul, integral_Fmaj ψ b (2 * s) hψ hs2]; congr 1; ring

include hψ hs in
/-- **Sampling estimate for `Φ`.** -/
theorem sampling_Phi (hb0 : 0 ≤ b) (hb : b < 1 / 2) :
    ‖Phi ψ b x‖ ≤ ∑' n : ℤ, ‖Phi ψ b n‖ * gk s x n +
      2 * (Real.sqrt 2 * (∫ θ in Set.Icc (-b) b, ‖ψ θ‖) *
        Real.exp (-π * (1 / 2 - b) ^ 2 / (2 * s))) := by
  have h := sampling_bound (hloc ψ b s x) (continuous_hloc ψ b s x hψ)
    (integrable_hloc ψ b s x hψ hs) (integrable_fourier_hloc ψ b s x hψ hs)
    (summable_hloc ψ b s x hψ hs) (fourier_hloc_isBigO ψ b s x hψ hs hb0) x
  have hx : hloc ψ b s x x = Phi ψ b x := by simp [hloc, gk]
  have hn : ∀ n : ℤ, ‖hloc ψ b s x n‖ = ‖Phi ψ b n‖ * gk s x n := fun n => by
    simp [hloc, norm_mul, Complex.norm_real, abs_of_pos (gk_pos s x n)]
  rw [hx] at h
  simp_rw [hn] at h
  have ht := tail_fourier_hloc ψ b s x hψ hs hb0 hb
  have ht' : (∫⁻ η in (cell 0)ᶜ, ‖𝓕 (hloc ψ b s x) η‖ₑ).toReal ≤
      Real.sqrt 2 * (∫ θ in Set.Icc (-b) b, ‖ψ θ‖) * Real.exp (-π * (1 / 2 - b) ^ 2 / (2 * s)) := by
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans (le_of_eq (ENNReal.toReal_ofReal ?_))
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun θ => norm_nonneg _))
      (Real.exp_pos _).le
  linarith

end Sampling

/-- `θ₀ = ∑ₙ e^{-πn²}`. -/
noncomputable def theta0 : ℝ := ∑' n : ℤ, gk 1 0 n

/-- **Theta bound**: `∑ₙ e^{-πs(n-x)²} ≤ θ₀/√s` for `0 < s ≤ 1`. -/
theorem theta_bound (s x : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
    ∑' n : ℤ, gk s x n ≤ theta0 / Real.sqrt s := by
  have hP := Complex.tsum_exp_neg_quadratic (a := (s : ℂ)) (by simpa using hs) (s * x : ℂ)
  have hterm : ∀ n : ℤ, ((gk s x n : ℝ) : ℂ) = (Real.exp (-π * s * x ^ 2) : ℂ) *
      Complex.exp (-π * s * n ^ 2 + 2 * π * (s * x) * n) := by
    intro n
    simp only [gk, Complex.ofReal_exp]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hnorm : ∀ n : ℤ, ‖Complex.exp (-π / s * (n + I * (s * x)) ^ 2)‖ =
      Real.exp (π * s * x ^ 2) * gk (1 / s) 0 n := by
    intro n
    rw [Complex.norm_exp, gk, ← Real.exp_add]
    congr 1
    have : (-π / (s : ℂ) * ((n : ℂ) + I * (s * x)) ^ 2).re =
        -π / s * n ^ 2 + π * s * x ^ 2 := by
      simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.div_re, Complex.div_im, Complex.neg_re, Complex.neg_im,
        Complex.normSq_ofReal]
      field_simp
      ring
    rw [this]; ring
  have hs1' : Summable fun n : ℤ => ‖Complex.exp (-π / s * (n + I * (s * x)) ^ 2)‖ := by
    simp_rw [hnorm]
    exact (summable_gk (1 / s) 0 (by positivity)).mul_left _
  have hsum : Summable fun n : ℤ => gk s x n := summable_gk s x hs
  have e1 : ((∑' n : ℤ, gk s x n : ℝ) : ℂ) = (Real.exp (-π * s * x ^ 2) : ℂ) *
      (1 / (s : ℂ) ^ (1 / 2 : ℂ) * ∑' n : ℤ, Complex.exp (-π / s * (n + I * (s * x)) ^ 2)) := by
    rw [Complex.ofReal_tsum]
    simp_rw [hterm]
    rw [tsum_mul_left, hP]
  have hnn : 0 ≤ ∑' n : ℤ, gk s x n := tsum_nonneg fun n => (gk_pos s x n).le
  have h1 : ∑' n : ℤ, gk s x n = ‖((∑' n : ℤ, gk s x n : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  rw [h1, e1, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have h2 : ‖(1 : ℂ) / (s : ℂ) ^ (1 / 2 : ℂ)‖ = 1 / Real.sqrt s := by
    rw [norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hs]
    have : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
    rw [this, Real.sqrt_eq_rpow]
  rw [h2]
  have h3 : ‖∑' n : ℤ, Complex.exp (-π / s * (n + I * (s * x)) ^ 2)‖ ≤
      Real.exp (π * s * x ^ 2) * theta0 := by
    refine (norm_tsum_le_tsum_norm hs1').trans ?_
    simp_rw [hnorm]
    rw [tsum_mul_left]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    refine Summable.tsum_le_tsum (fun n => ?_) (summable_gk (1 / s) 0 (by positivity))
      (summable_gk 1 0 one_pos)
    simp only [gk, sub_zero]
    apply Real.exp_le_exp.mpr
    have : (1 : ℝ) ≤ 1 / s := by rw [le_div_iff₀ hs]; linarith
    have hn : 0 ≤ ((n : ℝ)) ^ 2 := sq_nonneg _
    have key := mul_le_mul_of_nonneg_left this (mul_nonneg Real.pi_pos.le hn)
    nlinarith [key]
  calc Real.exp (-π * s * x ^ 2) * (1 / Real.sqrt s *
        ‖∑' n : ℤ, Complex.exp (-π / s * (n + I * (s * x)) ^ 2)‖)
      ≤ Real.exp (-π * s * x ^ 2) * (1 / Real.sqrt s * (Real.exp (π * s * x ^ 2) * theta0)) := by
        gcongr
    _ = theta0 / Real.sqrt s := by
        rw [show Real.exp (-π * s * x ^ 2) * (1 / Real.sqrt s * (Real.exp (π * s * x ^ 2) * theta0))
          = (Real.exp (-π * s * x ^ 2) * Real.exp (π * s * x ^ 2)) * theta0 / Real.sqrt s by ring,
          ← Real.exp_add]
        simp

theorem theta0_nonneg : 0 ≤ theta0 := tsum_nonneg fun n => (gk_pos 1 0 n).le

/-- **Window bound for `Φ`.** If `‖Φ(n)‖ ≤ K e^{-η|n|}` for the integers with `A ≤ σn ≤ B`, then
`‖Φ(x)‖` is exponentially small for `2A ≤ σx ≤ B/2`. -/
theorem Phi_window_bound (ψ : ℝ → ℂ) (b : ℝ) (hψ : IntegrableOn ψ (Set.Icc (-b) b))
    (hb0 : 0 ≤ b) (hb : b < 1 / 2) (K η : ℝ) (hK : 0 ≤ K) (hη : 0 < η)
    (hηd : η ≤ π * (1 / 2 - b) / 8) (A B σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hA : 1 ≤ A)
    (hsamp : ∀ n : ℤ, A ≤ σ * n → σ * n ≤ B → ‖Phi ψ b n‖ ≤ K * Real.exp (-η * |(n : ℝ)|))
    (x : ℝ) (hx1 : 2 * A ≤ σ * x) (hx2 : σ * x ≤ B / 2) :
    ‖Phi ψ b x‖ ≤ (K * theta0 * Real.sqrt (|x| / (1 / 2 - b)) +
        (∫ θ in Set.Icc (-b) b, ‖ψ θ‖) * theta0 * Real.sqrt (2 * |x| / (1 / 2 - b)) +
        2 * (Real.sqrt 2 * ∫ θ in Set.Icc (-b) b, ‖ψ θ‖)) * Real.exp (-η * |x| / 2) := by
  set d := 1 / 2 - b
  set P := ∫ θ in Set.Icc (-b) b, ‖ψ θ‖
  have hP : 0 ≤ P := integral_nonneg fun θ => norm_nonneg _
  have hd : 0 < d := by simp only [d]; linarith
  have hd1 : d ≤ 1 / 2 := by simp only [d]; linarith
  have habs : |x| = σ * x := by
    rcases hσ with rfl | rfl
    · rw [one_mul] at hx1 ⊢; exact abs_of_nonneg (by linarith)
    · rw [neg_one_mul] at hx1 ⊢; exact abs_of_neg (by linarith)
  have hx0 : 2 ≤ |x| := by rw [habs]; linarith
  set s := d / |x|
  have hs : 0 < s := by positivity
  have hs1 : s ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hsx : s * x ^ 2 = d * |x| := by
    simp only [s]; rw [← sq_abs]; field_simp
  have hsamp' := sampling_Phi ψ b s x hψ hs hb0 hb
  -- error term
  have herr : Real.exp (-π * d ^ 2 / (2 * s)) ≤ Real.exp (-η * |x| / 2) := by
    apply Real.exp_le_exp.mpr
    have : π * d ^ 2 / (2 * s) = π * d * |x| / 2 := by simp only [s]; field_simp
    rw [show -π * d ^ 2 / (2 * s) = -(π * d ^ 2 / (2 * s)) by ring, this]
    have : η * |x| ≤ π * d * |x| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _); nlinarith [Real.pi_pos]
    linarith
  -- termwise majorant
  set m : ℤ → ℝ := fun n => K * Real.exp (-η * |x| / 2) * gk s x n +
    P * Real.exp (-π * (s * x ^ 2) / 8) * gk (s / 2) x n
  have hterm : ∀ n : ℤ, ‖Phi ψ b n‖ * gk s x n ≤ m n := by
    intro n
    have hg := gk_pos s x n
    by_cases hnear : |(n : ℝ) - x| ≤ |x| / 2
    · have hb12 : A ≤ σ * n ∧ σ * n ≤ B := by
        rcases hσ with rfl | rfl
        · have hx : |x| = x := by rw [habs, one_mul]
          rw [hx, abs_le] at hnear
          rw [one_mul] at hx1 hx2 ⊢
          constructor <;> linarith [hnear.1, hnear.2]
        · have hx : |x| = -x := by rw [habs, neg_one_mul]
          rw [hx, abs_le] at hnear
          rw [neg_one_mul] at hx1 hx2 ⊢
          constructor <;> linarith [hnear.1, hnear.2]
      obtain ⟨hn1, hn2⟩ := hb12
      have hnx : |x| / 2 ≤ |(n : ℝ)| := by
        have := abs_sub_abs_le_abs_sub x n
        rw [abs_sub_comm] at this; linarith
      have h1 : ‖Phi ψ b n‖ ≤ K * Real.exp (-η * |x| / 2) := by
        refine (hsamp n hn1 hn2).trans (mul_le_mul_of_nonneg_left ?_ hK)
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left hnx hη.le
        linarith
      have h2 : 0 ≤ P * Real.exp (-π * (s * x ^ 2) / 8) * gk (s / 2) x n := by
        have := gk_pos (s / 2) x n; positivity
      simp only [m]
      nlinarith [mul_le_mul_of_nonneg_right h1 hg.le]
    · push Not at hnear
      have h1 : ‖Phi ψ b n‖ ≤ P := norm_Phi_real_le ψ b hψ n
      have h2 : gk s x n ≤ Real.exp (-π * (s * x ^ 2) / 8) * gk (s / 2) x n := by
        simp only [gk]; rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hq : x ^ 2 / 4 ≤ ((n : ℝ) - x) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hnear.le 2
          rw [div_pow, sq_abs, sq_abs] at this; linarith
        have := mul_le_mul_of_nonneg_left hq (le_of_lt (mul_pos Real.pi_pos hs))
        nlinarith
      have h3 : 0 ≤ K * Real.exp (-η * |x| / 2) * gk s x n := by positivity
      simp only [m]
      calc ‖Phi ψ b n‖ * gk s x n ≤ P * (Real.exp (-π * (s * x ^ 2) / 8) * gk (s / 2) x n) :=
            mul_le_mul h1 h2 hg.le hP
        _ ≤ _ := by linarith
  have hms : Summable m :=
    ((summable_gk s x hs).mul_left _).add ((summable_gk (s / 2) x (by positivity)).mul_left _)
  have hsumL : Summable fun n : ℤ => ‖Phi ψ b n‖ * gk s x n :=
    Summable.of_nonneg_of_le (fun n : ℤ => mul_nonneg (norm_nonneg _) (gk_pos s x n).le)
      (fun n : ℤ => mul_le_mul_of_nonneg_right (norm_Phi_real_le ψ b hψ n) (gk_pos s x n).le)
      ((summable_gk s x hs).mul_left P)
  have hsum : ∑' n : ℤ, ‖Phi ψ b n‖ * gk s x n ≤ ∑' n : ℤ, m n :=
    Summable.tsum_le_tsum hterm hsumL hms
  have htheta1 := theta_bound s x hs hs1
  have htheta2 := theta_bound (s / 2) x (by positivity) (by linarith)
  rw [Summable.tsum_add ((summable_gk s x hs).mul_left _) ((summable_gk (s / 2) x (by positivity)).mul_left _),
    tsum_mul_left, tsum_mul_left] at hsum
  have hsq1 : 1 / Real.sqrt s = Real.sqrt (|x| / d) := by
    simp only [s]; rw [one_div, ← Real.sqrt_inv, inv_div]
  have hsq2 : 1 / Real.sqrt (s / 2) = Real.sqrt (2 * |x| / d) := by
    simp only [s]; rw [one_div, ← Real.sqrt_inv]; congr 1; field_simp
  have he2 : Real.exp (-π * (s * x ^ 2) / 8) ≤ Real.exp (-η * |x| / 2) := by
    apply Real.exp_le_exp.mpr
    rw [hsx]
    have : η * |x| ≤ π * d * |x| / 4 := by
      have := mul_le_mul_of_nonneg_right hηd (abs_nonneg x)
      nlinarith [Real.pi_pos, abs_nonneg x]
    nlinarith
  set E := Real.exp (-η * |x| / 2)
  have hE : 0 < E := Real.exp_pos _
  have hth1 : theta0 / Real.sqrt s = theta0 * Real.sqrt (|x| / d) := by
    rw [div_eq_mul_one_div, hsq1]
  have hth2 : theta0 / Real.sqrt (s / 2) = theta0 * Real.sqrt (2 * |x| / d) := by
    rw [div_eq_mul_one_div, hsq2]
  have hθ := theta0_nonneg
  calc ‖Phi ψ b x‖
      ≤ (K * E * ∑' n : ℤ, gk s x n + P * Real.exp (-π * (s * x ^ 2) / 8) *
          ∑' n : ℤ, gk (s / 2) x n) + 2 * (Real.sqrt 2 * P * Real.exp (-π * d ^ 2 / (2 * s))) := by
        linarith
    _ ≤ (K * E * (theta0 * Real.sqrt (|x| / d)) + P * E * (theta0 * Real.sqrt (2 * |x| / d))) +
          2 * (Real.sqrt 2 * P * E) := by
        rw [← hth1, ← hth2]
        have t1 : K * E * ∑' n : ℤ, gk s x n ≤ K * E * (theta0 / Real.sqrt s) :=
          mul_le_mul_of_nonneg_left htheta1 (mul_nonneg hK hE.le)
        have hs2 : 0 ≤ ∑' n : ℤ, gk (s / 2) x n := tsum_nonneg fun n => (gk_pos _ x n).le
        have t2 : P * Real.exp (-π * (s * x ^ 2) / 8) * ∑' n : ℤ, gk (s / 2) x n ≤
            P * E * (theta0 / Real.sqrt (s / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left he2 hP) htheta2 hs2 (mul_nonneg hP hE.le)
        have t3 : 2 * (Real.sqrt 2 * P * Real.exp (-π * d ^ 2 / (2 * s))) ≤
            2 * (Real.sqrt 2 * P * E) := by
          have := mul_le_mul_of_nonneg_left herr (mul_nonneg (Real.sqrt_nonneg 2) hP)
          linarith
        linarith
    _ = _ := by ring

end MathFormal.Subspace.Windowed
