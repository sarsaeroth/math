import MathFormal.Subspace.WindowedPhi
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.Inversion

/-!
# Uniqueness: if `Φ ≡ 0` on `ℝ` then `ψ = 0` a.e. on `[-b, b]`
-/

open MeasureTheory Filter Topology Real Complex FourierTransform
open scoped ContDiff

namespace MathFormal.Subspace.Windowed

theorem fourierChar_smul (t : ℝ) (z : ℂ) : 𝐞 t • z = Complex.exp (↑(2 * π * t) * I) * z := by
  rw [Circle.smul_def, Real.fourierChar_apply]
  simp [Circle.coe_exp, smul_eq_mul]

theorem psi_ae_zero (ψ : ℝ → ℂ) (b : ℝ) (hψ : IntegrableOn ψ (Set.Icc (-b) b))
    (h : ∀ y : ℝ, Phi ψ b y = 0) :
    ∀ᵐ θ ∂((volume : Measure ℝ).restrict (Set.Icc (-b) b)), ψ θ = 0 := by
  set f : ℝ → ℂ := (Set.Icc (-b) b).indicator ψ
  have hfi : Integrable f := (integrable_indicator_iff measurableSet_Icc).mpr hψ
  have key : ∀ᵐ x ∂(volume : Measure ℝ), f x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hfi.locallyIntegrable fun g hg hgc => ?_
    set G : ℝ → ℂ := fun x => (g x : ℂ)
    have hGd : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp hg
    have hGc : HasCompactSupport G := hgc.comp_left Complex.ofReal_zero
    set S := hGc.toSchwartzMap hGd
    have hSx : ∀ x, S x = G x := fun x => rfl
    have hinv : 𝓕⁻ (𝓕 (S : ℝ → ℂ)) = (S : ℝ → ℂ) :=
      S.continuous.fourierInv_fourier_eq S.integrable (by
        rw [← SchwartzMap.fourier_coe]; exact (𝓕 S).integrable)
    have hFi : Integrable (𝓕 (S : ℝ → ℂ)) := by
      rw [← SchwartzMap.fourier_coe]; exact (𝓕 S).integrable
    have e1 : ∀ x, g x • f x = (∫ ξ, 𝐞 (ξ * x) • 𝓕 (S : ℝ → ℂ) ξ) * f x := by
      intro x
      have := congrFun hinv x
      rw [fourierInv_eq] at this
      simp only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial] at this
      rw [Complex.real_smul]
      rw [show ((g x : ℝ) : ℂ) = S x from rfl, ← this]
      congr 2; funext ξ; rw [mul_comm]
    simp_rw [e1]
    set H : ℝ → ℝ → ℂ := fun x ξ => 𝐞 (ξ * x) • 𝓕 (S : ℝ → ℂ) ξ * f x
    have hH : Integrable (Function.uncurry H) ((volume : Measure ℝ).prod volume) := by
      refine (hfi.norm.mul_prod hFi.norm).mono' ?_ (Eventually.of_forall fun p => ?_)
      · have hc : Continuous fun p : ℝ × ℝ => 𝐞 (p.2 * p.1) • 𝓕 (S : ℝ → ℂ) p.2 :=
          (Real.continuous_fourierChar.comp (by fun_prop)).smul
            ((𝓕 S).continuous.comp continuous_snd)
        exact hc.aestronglyMeasurable.mul hfi.aestronglyMeasurable.comp_fst
      · simp only [H, Function.uncurry, norm_mul, Circle.norm_smul, norm_norm]
        exact le_of_eq (mul_comm _ _)
    have e2 : ∀ x, (∫ ξ, 𝐞 (ξ * x) • 𝓕 (S : ℝ → ℂ) ξ) * f x = ∫ ξ, H x ξ := by
      intro x; rw [← integral_mul_const]
    simp_rw [e2]
    rw [integral_integral_swap hH]
    have e3 : ∀ ξ, ∫ x, H x ξ = 𝓕 (S : ℝ → ℂ) ξ * Phi ψ b (-ξ : ℝ) := by
      intro ξ
      simp only [H, fourierChar_smul]
      have : ∀ x, Complex.exp (↑(2 * π * (ξ * x)) * I) * 𝓕 (S : ℝ → ℂ) ξ * f x =
          𝓕 (S : ℝ → ℂ) ξ * (Complex.exp (↑(2 * π * (ξ * x)) * I) * f x) := fun x => by ring
      simp_rw [this]
      rw [integral_const_mul]
      congr 1
      simp only [f, Phi]
      rw [← integral_indicator measurableSet_Icc]
      congr 1; funext x
      by_cases hx : x ∈ Set.Icc (-b) b
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        rw [mul_comm]; congr 1; congr 1; push_cast; ring
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
    simp_rw [e3, h, mul_zero, integral_zero]
  have hres := ae_restrict_of_ae (s := Set.Icc (-b) b) key
  filter_upwards [hres, ae_restrict_mem measurableSet_Icc] with θ h1 h2
  simpa [f, Set.indicator_of_mem h2] using h1

end MathFormal.Subspace.Windowed
