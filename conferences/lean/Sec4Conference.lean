import Mathlib

/-!
# Section 4: exact identities for conference matrices (quadratic sign discrepancy)

* `conf_uncertainty_plus/minus` : for symmetric orthogonal `W` (`Wᵀ = W`, `W * W = 1`) and `x` with `x ⬝ x = n`,
  `x ⬝ W x = 2‖P₊x‖² − n = n − 2‖P₋x‖²`, where `2 P_± x = x ± W x`.
* `conf_sum` : `‖P₊x‖² + ‖P₋x‖² = ‖x‖²`.
* `conf_trace_four` : `C * C = d • 1` gives `tr (C^4) = n d²`.
* `diag_boolean` : for `x_i² = 1`, the diagonal contributes exactly `tr W`.
* `cosh_tanh_expand` : `exp (t s) = cosh t * (1 + s tanh t)` for `s = ±1`.
* `union_bound_threshold` : `-(1/4) log (1 - 15/16) = log 2`.
-/

open Matrix

namespace QuadSec4

variable {n : ℕ}

lemma mulVec_self_dot (W : Matrix (Fin n) (Fin n) ℝ) (hW : Wᵀ = W) (hO : W * W = 1) (x : Fin n → ℝ) :
    (W *ᵥ x) ⬝ᵥ (W *ᵥ x) = x ⬝ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hW, mulVec_mulVec, hO, one_mulVec]

lemma dot_comm_mulVec (W : Matrix (Fin n) (Fin n) ℝ) (_hW : Wᵀ = W) (x : Fin n → ℝ) :
    (W *ᵥ x) ⬝ᵥ x = x ⬝ᵥ (W *ᵥ x) := by
  rw [dotProduct_comm]

/-- `‖x + Wx‖² = 2‖x‖² + 2 xᵀWx` for symmetric orthogonal `W`. -/
lemma plus_sq (W : Matrix (Fin n) (Fin n) ℝ) (hW : Wᵀ = W) (hO : W * W = 1) (x : Fin n → ℝ) :
    (x + W *ᵥ x) ⬝ᵥ (x + W *ᵥ x) = 2 * (x ⬝ᵥ x) + 2 * (x ⬝ᵥ (W *ᵥ x)) := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add, mulVec_self_dot W hW hO,
    dot_comm_mulVec W hW]
  ring

lemma minus_sq (W : Matrix (Fin n) (Fin n) ℝ) (hW : Wᵀ = W) (hO : W * W = 1) (x : Fin n → ℝ) :
    (x - W *ᵥ x) ⬝ᵥ (x - W *ᵥ x) = 2 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ (W *ᵥ x)) := by
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, mulVec_self_dot W hW hO,
    dot_comm_mulVec W hW]
  ring

/-- With `P₊x = (x + Wx)/2`: `xᵀWx = 2‖P₊x‖² − ‖x‖²`. -/
theorem conf_uncertainty_plus (W : Matrix (Fin n) (Fin n) ℝ) (hW : Wᵀ = W) (hO : W * W = 1)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (W *ᵥ x) = 2 * (((1:ℝ)/2) • (x + W *ᵥ x) ⬝ᵥ ((1:ℝ)/2) • (x + W *ᵥ x)) - x ⬝ᵥ x := by
  rw [smul_dotProduct, dotProduct_smul, plus_sq W hW hO, smul_eq_mul, smul_eq_mul]
  ring

/-- With `P₋x = (x − Wx)/2`: `xᵀWx = ‖x‖² − 2‖P₋x‖²`. -/
theorem conf_uncertainty_minus (W : Matrix (Fin n) (Fin n) ℝ) (hW : Wᵀ = W) (hO : W * W = 1)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (W *ᵥ x) = x ⬝ᵥ x - 2 * (((1:ℝ)/2) • (x - W *ᵥ x) ⬝ᵥ ((1:ℝ)/2) • (x - W *ᵥ x)) := by
  rw [smul_dotProduct, dotProduct_smul, minus_sq W hW hO, smul_eq_mul, smul_eq_mul]
  ring

theorem conf_sum (W : Matrix (Fin n) (Fin n) ℝ) (hW : Wᵀ = W) (hO : W * W = 1) (x : Fin n → ℝ) :
    ((1:ℝ)/2) • (x + W *ᵥ x) ⬝ᵥ ((1:ℝ)/2) • (x + W *ᵥ x)
      + ((1:ℝ)/2) • (x - W *ᵥ x) ⬝ᵥ ((1:ℝ)/2) • (x - W *ᵥ x) = x ⬝ᵥ x := by
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [plus_sq W hW hO, minus_sq W hW hO]
  ring

/-- Conference trace identity: `C² = d·I` gives `tr C⁴ = n d²`. -/
theorem conf_trace_four (C : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) (hC : C * C = d • (1 : Matrix _ _ ℝ)) :
    Matrix.trace (C * C * (C * C)) = n * d ^ 2 := by
  rw [hC, smul_mul_smul_comm, one_mul, trace_smul, trace_one]
  simp [smul_eq_mul, Fintype.card_fin]
  ring

/-- For Boolean `x` the diagonal part of `xᵀWx` is exactly `tr W`. -/
theorem diag_boolean (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (hx : ∀ i, x i ^ 2 = 1) :
    ∑ i, W i i * x i * x i = Matrix.trace W := by
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag]
  rw [mul_assoc, ← pow_two, hx i, mul_one]

/-- High-temperature expansion, single edge: `e^{ts} = cosh t (1 + s tanh t)` for `s = ±1`. -/
theorem cosh_tanh_expand (t s : ℝ) (hs : s = 1 ∨ s = -1) :
    Real.exp (t * s) = Real.cosh t * (1 + s * Real.tanh t) := by
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  rw [Real.tanh_eq_sinh_div_cosh, mul_add, mul_one]
  rcases hs with rfl | rfl
  · field_simp
    rw [Real.cosh_add_sinh]
  · field_simp
    rw [← sub_eq_add_neg, Real.cosh_sub_sinh]

/-- The union-bound threshold: `−¼ log(1 − t²) = log 2` at `t² = 15/16`. -/
theorem union_bound_threshold : -(1/4 : ℝ) * Real.log (1 - 15/16) = Real.log 2 := by
  have h : (1 - 15/16 : ℝ) = (2 ^ 4)⁻¹ := by norm_num
  rw [h, Real.log_inv, Real.log_pow]
  push_cast
  ring

end QuadSec4
