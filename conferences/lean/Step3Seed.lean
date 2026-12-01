import Mathlib

/-!
# Step 3 (three-seed fresh-seed rounding): exact algebraic lemmas for the multi-label sign swap

Notes: `work/step3_seed/notes.md` (§1–§3). Only exact finite identities are formalised; the
probabilistic estimates (Lindeberg, Gaussian integration by parts, influence bounds) are not.

* `label_weight` / `label_weight_neg`: a weight with two own labels is `a + x b + y c + x y e`;
  with the product label `τ = x y` frozen, negating both labels gives the weight at `(-x, -y)`
  (this is why `X̂` is reached by the swap `σ ↦ -σ` with `τ` fixed).
* `swap_decomp`: if `f p = f (-p)` then `f x - f (-x) = (f x - f p) - (f (-x) - f (-p))`.
* `label_sq`: second-order term of the label part, `(sσ₁b + sσ₂c)² = b² + c² + 2σ₁σ₂bc`
  for signs; it does not depend on `s` and its only label-dependent part is the cross term.
* `label_sq_real`: same with a real (Gaussianised) second label: `b² + σ₂²c² + 2σ₁σ₂bc`.
* `label_mixed`: mixed second order between the step-1 label and the step-2 labels,
  `(sσ₁β)(sσ₁b + sσ₂c) = βb + σ₁σ₂βc`.
* `cross_avg` / `cross_influence`: two-point facts on `{±1}²` only: `¼ Σ εηΨ(ε,η)` equals a mixed
  difference and satisfies `|·| ≤ ¼(|Δ_εΨ(·,1)| + |Δ_εΨ(·,-1)|)`. (The probabilistic influence bounds
  this feeds into are NOT formalised.)
-/

namespace QuadStep3

/-- weight with two own labels, in multilinear form -/
def labelWeight (a b c e x y : ℝ) : ℝ := a + x * b + y * c + x * y * e

/-- negating both labels with the product label frozen at `τ = x y` -/
theorem label_weight_neg (a b c e x y : ℝ) :
    a + (-x) * b + (-y) * c + (x * y) * e = labelWeight a b c e (-x) (-y) := by
  unfold labelWeight; ring

/-- every function on `{±1}²` is a multilinear weight (coefficients by averaging) -/
theorem label_weight (f : ℝ → ℝ → ℝ) (x y : ℝ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    f x y = labelWeight ((f 1 1 + f 1 (-1) + f (-1) 1 + f (-1) (-1)) / 4)
      ((f 1 1 + f 1 (-1) - f (-1) 1 - f (-1) (-1)) / 4)
      ((f 1 1 - f 1 (-1) + f (-1) 1 - f (-1) (-1)) / 4)
      ((f 1 1 - f 1 (-1) - f (-1) 1 + f (-1) (-1)) / 4) x y := by
  unfold labelWeight
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> ring

/-- the sign-swap decomposition -/
theorem swap_decomp {α : Type*} [Neg α] (f : α → ℝ) (x p : α) (hp : f p = f (-p)) :
    f x - f (-x) = (f x - f p) - (f (-x) - f (-p)) := by
  rw [← hp]; ring

theorem label_sq (s σ₁ σ₂ b c : ℝ) (hs : s ^ 2 = 1) (h1 : σ₁ ^ 2 = 1) (h2 : σ₂ ^ 2 = 1) :
    (s * σ₁ * b + s * σ₂ * c) ^ 2 = b ^ 2 + c ^ 2 + 2 * (σ₁ * σ₂) * (b * c) := by
  have : (s * σ₁ * b + s * σ₂ * c) ^ 2
      = s ^ 2 * (σ₁ ^ 2 * b ^ 2 + σ₂ ^ 2 * c ^ 2 + 2 * (σ₁ * σ₂) * (b * c)) := by ring
  rw [this, hs, h1, h2]; ring

theorem label_sq_real (s σ₁ σ₂ b c : ℝ) (hs : s ^ 2 = 1) (h1 : σ₁ ^ 2 = 1) :
    (s * σ₁ * b + s * σ₂ * c) ^ 2 = b ^ 2 + σ₂ ^ 2 * c ^ 2 + 2 * (σ₁ * σ₂) * (b * c) := by
  have : (s * σ₁ * b + s * σ₂ * c) ^ 2
      = s ^ 2 * (σ₁ ^ 2 * b ^ 2 + σ₂ ^ 2 * c ^ 2 + 2 * (σ₁ * σ₂) * (b * c)) := by ring
  rw [this, hs, h1]; ring

theorem label_mixed (s σ₁ σ₂ β b c : ℝ) (hs : s ^ 2 = 1) (h1 : σ₁ ^ 2 = 1) :
    (s * σ₁ * β) * (s * σ₁ * b + s * σ₂ * c) = β * b + (σ₁ * σ₂) * (β * c) := by
  have : (s * σ₁ * β) * (s * σ₁ * b + s * σ₂ * c) = s ^ 2 * (σ₁ ^ 2 * β * b + σ₁ * σ₂ * β * c) := by
    ring
  rw [this, hs, h1]; ring

/-- `E[εηΨ]` over uniform `(ε, η) ∈ {±1}²` is a mixed difference -/
theorem cross_avg (Ψ : ℝ → ℝ → ℝ) :
    (1 * 1 * Ψ 1 1 + 1 * (-1) * Ψ 1 (-1) + (-1) * 1 * Ψ (-1) 1 + (-1) * (-1) * Ψ (-1) (-1)) / 4
      = ((Ψ 1 1 - Ψ (-1) 1) - (Ψ 1 (-1) - Ψ (-1) (-1))) / 4 := by ring

/-- ... hence bounded by the mean influence of `ε` alone (the bound used for the cross term) -/
theorem cross_influence (Ψ : ℝ → ℝ → ℝ) :
    |(1 * 1 * Ψ 1 1 + 1 * (-1) * Ψ 1 (-1) + (-1) * 1 * Ψ (-1) 1 + (-1) * (-1) * Ψ (-1) (-1)) / 4|
      ≤ (|Ψ 1 1 - Ψ (-1) 1| + |Ψ 1 (-1) - Ψ (-1) (-1)|) / 4 := by
  rw [cross_avg, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  gcongr
  exact abs_sub _ _

end QuadStep3
