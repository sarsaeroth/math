import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The entire function `Φ(z) = ∫_{-b}^{b} ψ(θ) e^{-2πizθ} dθ`

For `ψ` integrable on `[-b, b]`:
* `Φ` is entire;
* `‖Φ z‖ ≤ ‖ψ‖₁ e^{2πb|Im z|}`;
* `Φ(z) e^{2πibz}` is bounded by `‖ψ‖₁` on the closed upper half-plane.
-/

open MeasureTheory Filter Topology Real Complex Metric

namespace MathFormal.Subspace.Windowed

/-- `Φ(z) = ∫_{[-b, b]} ψ(θ) e^{-2πizθ} dθ`. -/
noncomputable def Phi (ψ : ℝ → ℂ) (b : ℝ) (z : ℂ) : ℂ :=
  ∫ θ in Set.Icc (-b) b, ψ θ * Complex.exp (-2 * π * I * z * θ)

theorem norm_exp_kernel (z : ℂ) (θ : ℝ) :
    ‖Complex.exp (-2 * π * I * z * θ)‖ = Real.exp (2 * π * z.im * θ) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem norm_exp_kernel_le (z : ℂ) (b θ : ℝ) (hθ : θ ∈ Set.Icc (-b) b) :
    ‖Complex.exp (-2 * π * I * z * θ)‖ ≤ Real.exp (2 * π * b * |z.im|) := by
  rw [norm_exp_kernel]
  apply Real.exp_le_exp.mpr
  have h1 : z.im * θ ≤ |z.im| * b := by
    calc z.im * θ ≤ |z.im * θ| := le_abs_self _
      _ = |z.im| * |θ| := abs_mul _ _
      _ ≤ |z.im| * b := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩)
          (abs_nonneg _)
  nlinarith [Real.pi_pos]

/-- **Growth bound.** -/
theorem norm_Phi_le (ψ : ℝ → ℂ) (b : ℝ) (hψ : IntegrableOn ψ (Set.Icc (-b) b)) (z : ℂ) :
    ‖Phi ψ b z‖ ≤ (∫ θ in Set.Icc (-b) b, ‖ψ θ‖) * Real.exp (2 * π * b * |z.im|) := by
  unfold Phi
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hψ.norm.mul_const _) (ae_restrict_of_forall_mem
    measurableSet_Icc fun θ hθ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_exp_kernel_le z b θ hθ) (norm_nonneg _)

theorem measurable_kernel (z : ℂ) :
    Measurable fun θ : ℝ => Complex.exp (-2 * π * I * z * θ) := by fun_prop

/-- **`Φ` is entire.** -/
theorem differentiable_Phi (ψ : ℝ → ℂ) (b : ℝ) (hψ : IntegrableOn ψ (Set.Icc (-b) b)) :
    Differentiable ℂ (Phi ψ b) := by
  intro z₀
  set μ := (volume : Measure ℝ).restrict (Set.Icc (-b) b)
  set F : ℂ → ℝ → ℂ := fun z θ => ψ θ * Complex.exp (-2 * π * I * z * θ)
  set F' : ℂ → ℝ → ℂ := fun z θ => ψ θ * ((-2 * π * I * θ) * Complex.exp (-2 * π * I * z * θ))
  set K := 2 * π * |b| * Real.exp (2 * π * b * (|z₀.im| + 1))
  have hb : ∀ θ ∈ Set.Icc (-b) b, |θ| ≤ |b| := fun θ hθ => by
    rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, le_abs_self b, neg_abs_le b]
  have hmeas : ∀ z, AEStronglyMeasurable (F z) μ := fun z =>
    hψ.aestronglyMeasurable.mul (measurable_kernel z).aestronglyMeasurable
  have hderiv : ∀ θ : ℝ, ∀ z : ℂ, HasDerivAt (F · θ) (F' z θ) z := by
    intro θ z
    have h1 : HasDerivAt (fun z : ℂ => -2 * π * I * z * θ) (-2 * π * I * θ) z := by
      have := ((hasDerivAt_id z).const_mul (-2 * π * I)).mul_const (θ : ℂ)
      simpa using this
    have h2 := h1.cexp
    have h3 := h2.const_mul (ψ θ)
    simpa [F, F', mul_comm, mul_left_comm, mul_assoc] using h3
  have hint : Integrable (F z₀) μ :=
    hψ.mul_of_top_left (memLp_top_of_bound (measurable_kernel z₀).aestronglyMeasurable
      (Real.exp (2 * π * b * |z₀.im|)) (ae_restrict_of_forall_mem measurableSet_Icc
        fun θ hθ => norm_exp_kernel_le z₀ b θ hθ))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (x₀ := z₀) (ball_mem_nhds z₀ one_pos) (Eventually.of_forall hmeas)
    hint
    (hψ.aestronglyMeasurable.mul (by fun_prop : Measurable fun θ : ℝ =>
      (-2 * π * I * θ) * Complex.exp (-2 * π * I * z₀ * θ)).aestronglyMeasurable)
    (bound := fun θ => ‖ψ θ‖ * K)
    (ae_restrict_of_forall_mem measurableSet_Icc fun θ hθ z hz => ?_)
    (hψ.norm.mul_const K) (Eventually.of_forall fun θ z _ => hderiv θ z)
  · exact h.2.differentiableAt
  · rw [mem_ball, dist_eq_norm] at hz
    have him : |z.im| ≤ |z₀.im| + 1 := by
      have := abs_im_le_norm (z - z₀)
      rw [sub_im] at this
      have := abs_sub_abs_le_abs_sub z.im z₀.im
      linarith
    show ‖ψ θ * ((-2 * π * I * θ) * Complex.exp (-2 * π * I * z * θ))‖ ≤ ‖ψ θ‖ * K
    rw [norm_mul, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have e1 : ‖(-2 * π * I * θ : ℂ)‖ = 2 * π * |θ| := by
      simp [Complex.norm_real, abs_of_pos Real.pi_pos]
    rw [e1]
    have hb0 : 0 ≤ b := by linarith [hθ.1, hθ.2]
    calc 2 * π * |θ| * ‖Complex.exp (-2 * π * I * z * θ)‖
        ≤ 2 * π * |b| * Real.exp (2 * π * b * |z.im|) :=
          mul_le_mul (by have := hb θ hθ; nlinarith [Real.pi_pos]) (norm_exp_kernel_le z b θ hθ)
            (norm_nonneg _) (by positivity)
      _ ≤ K := by
          simp only [K]
          gcongr

/-- `Φ(z) e^{2πibz}` is bounded by `‖ψ‖₁` on the closed upper half-plane. -/
theorem norm_Phi_mul_exp_le (ψ : ℝ → ℂ) (b : ℝ) (hψ : IntegrableOn ψ (Set.Icc (-b) b))
    (z : ℂ) (hz : 0 ≤ z.im) :
    ‖Phi ψ b z * Complex.exp (2 * π * I * b * z)‖ ≤ ∫ θ in Set.Icc (-b) b, ‖ψ θ‖ := by
  rw [norm_mul]
  have h1 := norm_Phi_le ψ b hψ z
  have h2 : ‖Complex.exp (2 * π * I * b * z)‖ = Real.exp (-(2 * π * b * z.im)) := by
    rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
  rw [h2, abs_of_nonneg hz] at *
  calc ‖Phi ψ b z‖ * Real.exp (-(2 * π * b * z.im))
      ≤ (∫ θ in Set.Icc (-b) b, ‖ψ θ‖) * Real.exp (2 * π * b * z.im) *
          Real.exp (-(2 * π * b * z.im)) := by gcongr
    _ = ∫ θ in Set.Icc (-b) b, ‖ψ θ‖ := by rw [mul_assoc, ← Real.exp_add]; simp

end MathFormal.Subspace.Windowed
