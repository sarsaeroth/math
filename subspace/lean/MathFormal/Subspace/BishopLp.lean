import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Bounded multipliers and the Bishop operator on `L^p(𝕋)`

`𝕋 = ℝ/ℤ` with Haar (Lebesgue) probability measure. For a bounded a.e.-strongly measurable
`χ : 𝕋 → ℂ`, `mulLp χ` is multiplication by `χ` on `Lp ℂ p`. The Bishop operator is
`T_α g = w · (g ∘ (· + α))`, where `w(t) ∈ [0, 1)` is the representative of `t`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MathFormal.Subspace.Bishop

/-- The circle `ℝ/ℤ`. -/
abbrev Circ := AddCircle (1 : ℝ)

variable {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)]

/-- Bounded multipliers. -/
def IsBddMul (χ : Circ → ℂ) : Prop :=
  AEStronglyMeasurable χ (volume : Measure Circ) ∧ ∃ C, 0 ≤ C ∧ ∀ x, ‖χ x‖ ≤ C

theorem memLp_mul {χ : Circ → ℂ} (hχ : IsBddMul χ) (g : Lp ℂ p (volume : Measure Circ)) :
    MemLp (fun x => χ x * g x) p volume := by
  obtain ⟨hm, C, hC0, hC⟩ := hχ
  refine ((Lp.memLp g).const_smul (C : ℂ)).of_le (hm.mul (Lp.aestronglyMeasurable g)) ?_
  refine Eventually.of_forall fun x => ?_
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hC0]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

open Classical in
/-- Multiplication by a bounded function (zero if `χ` is not a bounded multiplier). -/
noncomputable def mulLp (χ : Circ → ℂ) (g : Lp ℂ p (volume : Measure Circ)) :
    Lp ℂ p (volume : Measure Circ) :=
  if h : IsBddMul χ then (memLp_mul h g).toLp _ else 0

theorem coeFn_mulLp {χ : Circ → ℂ} (hχ : IsBddMul χ) (g : Lp ℂ p (volume : Measure Circ)) :
    mulLp χ g =ᵐ[volume] fun x => χ x * g x := by
  rw [mulLp, dif_pos hχ]
  exact MemLp.coeFn_toLp _

theorem IsBddMul.of_continuous (χ : C(Circ, ℂ)) : IsBddMul χ := by
  refine ⟨χ.continuous.aestronglyMeasurable, ‖χ‖, norm_nonneg _, fun x => ?_⟩
  exact χ.norm_coe_le_norm x

theorem IsBddMul.mul {χ₁ χ₂ : Circ → ℂ} (h₁ : IsBddMul χ₁) (h₂ : IsBddMul χ₂) :
    IsBddMul (fun x => χ₁ x * χ₂ x) := by
  obtain ⟨m₁, C₁, hC₁, b₁⟩ := h₁
  obtain ⟨m₂, C₂, hC₂, b₂⟩ := h₂
  refine ⟨m₁.mul m₂, C₁ * C₂, by positivity, fun x => ?_⟩
  rw [norm_mul]; exact mul_le_mul (b₁ x) (b₂ x) (norm_nonneg _) hC₁

theorem IsBddMul.sub {χ₁ χ₂ : Circ → ℂ} (h₁ : IsBddMul χ₁) (h₂ : IsBddMul χ₂) :
    IsBddMul (fun x => χ₁ x - χ₂ x) := by
  obtain ⟨m₁, C₁, hC₁, b₁⟩ := h₁
  obtain ⟨m₂, C₂, hC₂, b₂⟩ := h₂
  refine ⟨m₁.sub m₂, C₁ + C₂, by positivity, fun x => ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add (b₁ x) (b₂ x))

theorem IsBddMul.add {χ₁ χ₂ : Circ → ℂ} (h₁ : IsBddMul χ₁) (h₂ : IsBddMul χ₂) :
    IsBddMul (fun x => χ₁ x + χ₂ x) := by
  obtain ⟨m₁, C₁, hC₁, b₁⟩ := h₁
  obtain ⟨m₂, C₂, hC₂, b₂⟩ := h₂
  refine ⟨m₁.add m₂, C₁ + C₂, by positivity, fun x => ?_⟩
  exact (norm_add_le _ _).trans (add_le_add (b₁ x) (b₂ x))

theorem IsBddMul.const (c : ℂ) : IsBddMul (fun _ => c) :=
  ⟨aestronglyMeasurable_const, ‖c‖, norm_nonneg _, fun _ => le_rfl⟩

theorem IsBddMul.indicator {s : Set Circ} (hs : MeasurableSet s) :
    IsBddMul (s.indicator fun _ => (1 : ℂ)) := by
  refine ⟨(aestronglyMeasurable_const.indicator hs), 1, zero_le_one, fun x => ?_⟩
  by_cases h : x ∈ s <;> simp [h]

theorem mulLp_mul {χ₁ χ₂ : Circ → ℂ} (h₁ : IsBddMul χ₁) (h₂ : IsBddMul χ₂)
    (g : Lp ℂ p (volume : Measure Circ)) :
    mulLp χ₁ (mulLp χ₂ g) = mulLp (fun x => χ₁ x * χ₂ x) g := by
  apply Lp.ext
  filter_upwards [coeFn_mulLp h₁ (mulLp χ₂ g), coeFn_mulLp h₂ g,
    coeFn_mulLp (h₁.mul h₂) g] with x e1 e2 e3
  rw [e1, e2, e3]; ring

theorem mulLp_add_left {χ₁ χ₂ : Circ → ℂ} (h₁ : IsBddMul χ₁) (h₂ : IsBddMul χ₂)
    (g : Lp ℂ p (volume : Measure Circ)) :
    mulLp (fun x => χ₁ x + χ₂ x) g = mulLp χ₁ g + mulLp χ₂ g := by
  apply Lp.ext
  filter_upwards [coeFn_mulLp h₁ g, coeFn_mulLp h₂ g, coeFn_mulLp (h₁.add h₂) g,
    Lp.coeFn_add (mulLp χ₁ g) (mulLp χ₂ g)] with x e1 e2 e3 e4
  rw [e4, Pi.add_apply, e1, e2, e3]; ring

theorem mulLp_sub_left {χ₁ χ₂ : Circ → ℂ} (h₁ : IsBddMul χ₁) (h₂ : IsBddMul χ₂)
    (g : Lp ℂ p (volume : Measure Circ)) :
    mulLp (fun x => χ₁ x - χ₂ x) g = mulLp χ₁ g - mulLp χ₂ g := by
  apply Lp.ext
  filter_upwards [coeFn_mulLp h₁ g, coeFn_mulLp h₂ g, coeFn_mulLp (h₁.sub h₂) g,
    Lp.coeFn_sub (mulLp χ₁ g) (mulLp χ₂ g)] with x e1 e2 e3 e4
  rw [e4, Pi.sub_apply, e1, e2, e3]; ring

theorem mulLp_const (c : ℂ) (g : Lp ℂ p (volume : Measure Circ)) :
    mulLp (fun _ => c) g = c • g := by
  apply Lp.ext
  filter_upwards [coeFn_mulLp (IsBddMul.const c) g, Lp.coeFn_smul c g] with x e1 e2
  rw [e1, e2]; rfl

theorem mulLp_one (g : Lp ℂ p (volume : Measure Circ)) : mulLp (fun _ => (1 : ℂ)) g = g := by
  rw [mulLp_const, one_smul]

theorem mulLp_congr {χ₁ χ₂ : Circ → ℂ} (h₁ : IsBddMul χ₁) (h₂ : IsBddMul χ₂)
    (h : χ₁ =ᵐ[volume] χ₂) (g : Lp ℂ p (volume : Measure Circ)) : mulLp χ₁ g = mulLp χ₂ g := by
  apply Lp.ext
  filter_upwards [coeFn_mulLp h₁ g, coeFn_mulLp h₂ g, h] with x e1 e2 e3
  rw [e1, e2, e3]

/-- The `Lp` norm of `mulLp χ g` is at most `C ‖g‖`. -/
theorem norm_mulLp_le {χ : Circ → ℂ} (hχ : IsBddMul χ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ x, ‖χ x‖ ≤ C) (g : Lp ℂ p (volume : Measure Circ)) : ‖mulLp χ g‖ ≤ C * ‖g‖ := by
  have h1 : eLpNorm (mulLp χ g : Circ → ℂ) p volume ≤
      eLpNorm ((C : ℂ) • (g : Circ → ℂ)) p volume := by
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
    filter_upwards [coeFn_mulLp hχ g] with x e
    rw [e, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hC0]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  have h2 : eLpNorm ((C : ℂ) • (g : Circ → ℂ)) p volume = ‖(C : ℂ)‖ₑ * eLpNorm g p volume :=
    eLpNorm_const_smul (C : ℂ) (g : Circ → ℂ) p volume
  rw [Lp.norm_def, Lp.norm_def]
  have hfin : eLpNorm (g : Circ → ℂ) p volume ≠ ∞ := Lp.eLpNorm_ne_top g
  calc (eLpNorm (mulLp χ g) p volume).toReal
      ≤ (‖(C : ℂ)‖ₑ * eLpNorm g p volume).toReal := by
        rw [← h2]
        exact ENNReal.toReal_mono (by rw [h2]; exact ENNReal.mul_ne_top (by simp) hfin) h1
    _ = C * (eLpNorm g p volume).toReal := by
        rw [ENNReal.toReal_mul]
        simp [abs_of_nonneg hC0]

/-- **Dominated convergence for multipliers.** -/
theorem tendsto_mulLp (hp : p ≠ ∞) {χ : ℕ → Circ → ℂ} {χ₀ : Circ → ℂ}
    (hχ : ∀ n, IsBddMul (χ n)) (hχ₀ : IsBddMul χ₀) (C : ℝ) (hC : ∀ n x, ‖χ n x‖ ≤ C)
    (hlim : ∀ᵐ x ∂(volume : Measure Circ), Tendsto (fun n => χ n x) atTop (𝓝 (χ₀ x)))
    (g : Lp ℂ p (volume : Measure Circ)) :
    Tendsto (fun n => mulLp (χ n) g) atTop (𝓝 (mulLp χ₀ g)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  have hui : UnifIntegrable (fun n => (mulLp (χ n) g : Circ → ℂ)) p volume := by
    have h0 := unifIntegrable_const (ι := ℕ) (μ := (volume : Measure Circ)) hp1.out hp
      ((Lp.memLp g).const_smul (C : ℂ))
    rw [unifIntegrable_iff] at h0 ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := h0 ε hε
    refine ⟨δ, hδ, fun n s hμs => ?_⟩
    refine le_trans (eLpNorm_mono_ae (Lp.aestronglyMeasurable _).restrict ?_) (hδ' 0 s hμs)
    filter_upwards [ae_restrict_of_ae (coeFn_mulLp (hχ n) g)] with x e
    simp only [e, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hC0]
    exact mul_le_mul_of_nonneg_right (hC n x) (norm_nonneg _)
  have := tendsto_Lp_finite_of_tendsto_ae hp1.out hp (fun n => Lp.aestronglyMeasurable _)
    (Lp.memLp (mulLp χ₀ g)) hui ?_
  · exact this
  filter_upwards [hlim, coeFn_mulLp hχ₀ g, ae_all_iff.mpr fun n => coeFn_mulLp (hχ n) g]
    with x hx e0 en
  rw [e0]
  simp only [en]
  exact hx.mul_const _

end MathFormal.Subspace.Bishop
