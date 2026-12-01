/-
Copyright (c) 2026. Released under Apache 2.0 license.

# The parity bracket of Lemma 1 (Eulerian criterion)

For `χ : 𝔽_q^× → R^×` and `n : ℕ`, with `𝔽_q ⊆ R` a field,
`∑_{c ∈ 𝔽_q^×} χ(c) c^{-n}` equals `q - 1` if `χ(c) = cⁿ` for all `c`, and `0` otherwise.
In Lemma 1 this bracket multiplies `L(n,χ)` in `∑_{a ≠ 0} χ(a) a^{-n}`; it is nonzero exactly in
the Eulerian case `χ = (·)ⁿ` on `𝔽_q^×`.
-/
import Mathlib

namespace CatalanFF

variable {K R : Type*} [Field K] [Fintype K] [DecidableEq K] [Field R]

/-- The parity bracket of Lemma 1. -/
theorem parity_bracket (ι : K →+* R) (χ : Kˣ →* Rˣ) (n : ℕ) [Decidable (∀ c : Kˣ, (χ c : R) = ι c ^ n)] :
    ∑ c : Kˣ, (χ c : R) * (ι c ^ n)⁻¹
      = if ∀ c : Kˣ, (χ c : R) = ι c ^ n then (Fintype.card Kˣ : R) else 0 := by
  classical
  let u : Kˣ →* Rˣ := Units.map ι.toMonoidHom
  let f : Kˣ →* R := (Units.coeHom R).comp (χ * (u ^ n)⁻¹)
  have hf : ∀ c, f c = (χ c : R) * (ι c ^ n)⁻¹ := by
    intro c
    simp [f, u, Units.val_mul, Units.val_pow_eq_pow_val]
  simp_rw [← hf]
  have hiff : f = 1 ↔ ∀ c : Kˣ, (χ c : R) = ι c ^ n := by
    constructor
    · intro h c
      have h1 := congrArg (fun g : Kˣ →* R => g c) h
      simp only [hf, MonoidHom.one_apply] at h1
      have hne : (ι c ^ n : R) ≠ 0 := pow_ne_zero _ (by simp)
      field_simp at h1
      exact h1
    · intro h
      ext c
      rw [hf, h c, MonoidHom.one_apply, mul_inv_cancel₀ (pow_ne_zero _ (by simp))]
  split_ifs with h
  · rw [hiff.mpr h]
    simp
  · exact sum_hom_units_eq_zero f (fun h' => h (hiff.mp h'))

end CatalanFF
