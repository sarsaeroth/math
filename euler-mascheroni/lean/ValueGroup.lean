import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# The value group of `∫₀^∞ (A log x + B) e^{-x} dx`

Note `directions/16_fable_open_threads.md` §1.1 (correcting note 04): since
`∫₀^∞ x^k e^{-x} log x dx = Γ'(k+1) = k! (H_k - γ)` and `k! H_k ∈ ℤ`, the values of
integer log-polynomials lie in `ℤ + ℤγ` (not merely in `ℤγ + (1/d_N) ℤ`).

* `factorial_mul_harmonic_eq` : `k! H_k = ∑_{j < k} k!/(j+1)` (a sum of integers).
* `factorial_mul_harmonic_isInt` : `k! H_k ∈ ℤ`.
* `deriv_Gamma_nat_mem` : `Γ'(k+1) = z - k! γ` for an integer `z`.
-/

namespace EulerMascheroni.ValueGroup

open Nat Finset

/-- `k! H_k = ∑_{j < k} k!/(j+1)`, each summand a natural number. -/
theorem factorial_mul_harmonic_eq (k : ℕ) :
    (k ! : ℚ) * harmonic k = ((∑ j ∈ range k, k ! / (j + 1) : ℕ) : ℚ) := by
  rw [harmonic, mul_sum]
  push_cast
  refine sum_congr rfl fun j hj => ?_
  have hj : j + 1 ≤ k := mem_range.mp hj
  rw [Nat.cast_div (Nat.dvd_factorial (Nat.succ_pos j) hj) (by positivity)]
  push_cast
  ring

/-- **`k! H_k` is an integer** (note 16 §1.1). -/
theorem factorial_mul_harmonic_isInt (k : ℕ) : ∃ z : ℤ, (k ! : ℚ) * harmonic k = z :=
  ⟨_, by rw [factorial_mul_harmonic_eq]; exact (Int.cast_natCast _).symm⟩

/-- `Γ'(k+1) = k! (H_k - γ) ∈ ℤ + ℤγ`, with `γ`-coefficient `-k!`. -/
theorem deriv_Gamma_nat_mem (k : ℕ) :
    ∃ z : ℤ, deriv Real.Gamma (k + 1) = z - k ! * Real.eulerMascheroniConstant := by
  obtain ⟨z, hz⟩ := factorial_mul_harmonic_isInt k
  refine ⟨z, ?_⟩
  rw [Real.deriv_Gamma_nat]
  have : (((k ! : ℚ) * harmonic k : ℚ) : ℝ) = ((z : ℚ) : ℝ) := congrArg _ hz
  push_cast at this
  linear_combination this

end EulerMascheroni.ValueGroup
