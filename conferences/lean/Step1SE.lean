import Mathlib

/-!
# Track SE: divergence-free two-step AMP value is spectrum-universal up to a κ₃ term

Fan (2022) state evolution for 3 iterates (u₁ = ε, u₂ = r, u₃ = X), κ₁ = 0, κ₂ = 1.
`Φ` is strictly lower triangular with `Φ₂₁ = 0` (divergence-free u₂), `Δ` is the symmetric Gram matrix (Δ₁₁ = 1).
  Σ = Σ_{j=0}^{4} κ_{j+2} Θ^{(j)},  Θ^{(j)} = Σ_{i=0}^{j} Φ^i Δ (Φᵀ)^{j-i},  B = Σ_{j=0}^{2} κ_{j+1} (Φᵀ)^j.
Objective 2J = Σ₃₁φ₃₁ + Σ₃₂φ₃₂ + b₃₁Δ₁₃ + b₃₂Δ₂₃ with b₃ₛ = B ₛ₃.
Claim: 2J = 2(φ₃₁Δ₁₃ + φ₃₂Δ₂₃) + κ₃ (φ₃₁² + 2φ₃₁φ₃₂Δ₁₂ + φ₃₂²Δ₂₂), independent of κ₄, κ₅, κ₆.
-/

open Matrix

namespace QuadStep1SE

/-- Structural step: if `Φ² = 0` and `(Φᵀ)² = 0` then all higher Θ⁽ʲ⁾ (j ≥ 3) vanish, Θ⁽²⁾ = ΦΔΦᵀ,
and the κ₃-term of B vanishes.  (Pure ring identities in any matrix ring.) -/
theorem theta_collapse {R : Type*} [Ring R] (Φ Φt Δ : R) (h1 : Φ * Φ = 0) (h2 : Φt * Φt = 0) :
    (Φ * Φ * Δ + Φ * Δ * Φt + Δ * (Φt * Φt) = Φ * Δ * Φt) ∧
    (Φ * Φ * Φ * Δ + Φ * Φ * Δ * Φt + Φ * Δ * (Φt * Φt) + Δ * (Φt * Φt * Φt) = 0) ∧
    (Φ * Φ * Φ * Φ * Δ + Φ * Φ * Φ * Δ * Φt + Φ * Φ * Δ * (Φt * Φt) + Φ * Δ * (Φt * Φt * Φt)
      + Δ * (Φt * Φt * Φt * Φt) = 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [h1, h2, mul_assoc, ← mul_assoc Φt Φt]
  all_goals simp [← mul_assoc, h1, h2]

/-- Entry computation for the collapsed state evolution with `Φ` having only last row `(p31, p32, 0)`. -/
theorem divfree_value (p31 p32 d12 d13 d22 d23 k3 k4 : ℝ) :
    -- entries (2,0),(2,1) of Σ = Δ + k3(ΦΔ + ΔΦᵀ) + k4 ΦΔΦᵀ, written out; B = Φᵀ.
    let s20 := d13 + k3 * (p31 * 1 + p32 * d12 + (d13 * 0 + d23 * 0 + 0 * 0))
              + k4 * (p31 * (1 * 0 + d12 * 0 + d13 * 0) + p32 * (d12 * 0 + d22 * 0 + d23 * 0))
    let s21 := d23 + k3 * (p31 * d12 + p32 * d22 + 0)
              + k4 * 0
    s20 * p31 + s21 * p32 + p31 * d13 + p32 * d23
      = 2 * (p31 * d13 + p32 * d23) + k3 * (p31 ^ 2 + 2 * p31 * p32 * d12 + p32 ^ 2 * d22) := by
  intro s20 s21
  simp only [s20, s21]
  ring

end QuadStep1SE
