import Mathlib
import Opt

/-!
# Exponent bookkeeping

The elementary numerical facts used in the sections "Proof of Theorem f" and
"Proof of Theorem Q" of `round58/global/note.tex`, and the exponent arithmetic in the
proof of Lemma `lem:HB2`.
-/

namespace Sylvester

/-! ## Proof of Theorem f / Theorem Q -/

/-- `ϑ₁ = 29/100 - ε₀/8`. -/
noncomputable def theta1 (ε₀ : ℝ) : ℝ := 29 / 100 - ε₀ / 8

/-- `ϑ₂ = 29/100 - (13/100) ε₀`. -/
noncomputable def theta2 (ε₀ : ℝ) : ℝ := 29 / 100 - 13 / 100 * ε₀

/-- `341/2500 > 1/8`. -/
theorem coeff_gt : (1 : ℝ) / 8 < 341 / 2500 := by norm_num

/-- `ϑ₁ ∈ [0.2837, 0.29]` for `0 < ε₀ ≤ 1/20` (in fact `ϑ₁ < 0.29`). -/
theorem theta1_mem (ε₀ : ℝ) (hε : 0 < ε₀) (hε' : ε₀ ≤ 1 / 20) :
    2837 / 10000 ≤ theta1 ε₀ ∧ theta1 ε₀ < 29 / 100 := by
  unfold theta1; constructor <;> linarith

/-- `ϑ₂ ∈ [0.2835, 0.29)` for `0 < ε₀ ≤ 1/20`. -/
theorem theta2_mem (ε₀ : ℝ) (hε : 0 < ε₀) (hε' : ε₀ ≤ 1 / 20) :
    2835 / 10000 ≤ theta2 ε₀ ∧ theta2 ε₀ < 29 / 100 := by
  unfold theta2; constructor <;> linarith

/-- In particular `ϑ₂ ≥ 0.28`, which is what Reuss's reductions need. -/
theorem theta2_ge (ε₀ : ℝ) (hε' : ε₀ ≤ 1 / 20) : 28 / 100 ≤ theta2 ε₀ := by
  unfold theta2; linarith

/-- `θ* < ϑ₂ < ϑ₁`; more precisely `ϑ₁ - ϑ₂ = ε₀/200` and `ϑ₁ - θ* = (57/5000) ε₀`. -/
theorem theta_order (ε₀ : ℝ) (hε : 0 < ε₀) :
    thetaStar ε₀ < theta2 ε₀ ∧ theta2 ε₀ < theta1 ε₀ ∧
      theta1 ε₀ - theta2 ε₀ = ε₀ / 200 ∧ theta1 ε₀ - thetaStar ε₀ = 57 / 5000 * ε₀ := by
  unfold thetaStar theta1 theta2
  refine ⟨by linarith, by linarith, by ring, by ring⟩

/-- Excluded solutions in Theorem Q: `x^ε y = x^{ϑ₂ + ε}` is `≤ x^{ϑ₁}` once `ε < ε₀/200`
(strictly smaller exponent). -/
theorem theta2_add_lt (ε₀ ε : ℝ) (hε : ε < ε₀ / 200) : theta2 ε₀ + ε < theta1 ε₀ := by
  unfold theta1 theta2; linarith

/-- Exponent form of `x^{3/5}/y^{3/2} ≤ x^{9/50}` for `y = x^ϑ`, `ϑ ≥ 0.28`. -/
theorem exp_case1 (ϑ : ℝ) (h : 28 / 100 ≤ ϑ) : 3 / 5 - 3 / 2 * ϑ ≤ 9 / 50 := by linarith

/-- Exponent form of `x^2/y^7 ≤ x^{0.04}` for `y = x^ϑ`, `ϑ ≥ 0.28`. -/
theorem exp_case2 (ϑ : ℝ) (h : 28 / 100 ≤ ϑ) : 2 - 7 * ϑ ≤ 4 / 100 := by linarith

/-- `D/E ≤ x^{0.04}` gives `V/U = (D/E)^{3/2} ≤ x^{0.06}`. -/
theorem exp_case2' : (3 : ℝ) / 2 * (4 / 100) = 6 / 100 := by norm_num

/-- Real-power form: for `x ≥ 1`, `y = x^ϑ`, `ϑ ≥ 0.28`: `x^{3/5}/y^{3/2} ≤ x^{9/50}`. -/
theorem rpow_case1 (x ϑ : ℝ) (hx : 1 ≤ x) (h : 28 / 100 ≤ ϑ) :
    x ^ (3 / 5 : ℝ) / (x ^ ϑ) ^ (3 / 2 : ℝ) ≤ x ^ (9 / 50 : ℝ) := by
  have hx0 : 0 < x := by linarith
  rw [← Real.rpow_mul hx0.le, ← Real.rpow_sub hx0]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

/-- Real-power form: for `x ≥ 1`, `y = x^ϑ`, `ϑ ≥ 0.28`: `x^2/y^7 ≤ x^{0.04}`. -/
theorem rpow_case2 (x ϑ : ℝ) (hx : 1 ≤ x) (h : 28 / 100 ≤ ϑ) :
    x ^ (2 : ℕ) / (x ^ ϑ) ^ (7 : ℕ) ≤ x ^ (4 / 100 : ℝ) := by
  have hx0 : 0 < x := by linarith
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_sub hx0]
  exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)

/-- Theorem f: there are `δ, ε > 0` (and a margin `η > 0`, absorbing the `(1+o(1))`
factor and the `N^{o(1)}` losses) with `(1+δ)^2 (0.29 - (341/2500) ε₀) + ε + η ≤ ϑ₁`. -/
theorem exists_delta_eps (ε₀ : ℝ) (hε : 0 < ε₀) (hε' : ε₀ ≤ 1 / 20) :
    ∃ δ > 0, ∃ ε > 0, ∃ η > 0,
      (1 + δ) ^ 2 * (29 / 100 - 341 / 2500 * ε₀) + ε + η ≤ theta1 ε₀ := by
  refine ⟨ε₀ / 200, by positivity, ε₀ / 1000, by positivity, ε₀ / 1000, by positivity, ?_⟩
  unfold theta1
  nlinarith [mul_pos hε hε]

/-- The statement as phrased in the task: `∃ δ ε > 0, (1+δ)^2 θ* + ε ≤ ϑ₁`. -/
theorem exists_delta_eps' (ε₀ : ℝ) (hε : 0 < ε₀) (hε' : ε₀ ≤ 1 / 20) :
    ∃ δ > 0, ∃ ε > 0, (1 + δ) ^ 2 * (29 / 100 - 341 / 2500 * ε₀) + ε ≤ theta1 ε₀ := by
  obtain ⟨δ, hδ, ε, hεp, η, hη, h⟩ := exists_delta_eps ε₀ hε hε'
  exact ⟨δ, hδ, ε, hεp, by linarith⟩

/-- Theorem Q: the same with a single factor `(1+δ)` (from `μ'` in Lemma `lem:opt`
with the floor), giving `N(x;D,E) ≪ x^{ϑ₁ - η}`. -/
theorem exists_delta_eps_Q (ε₀ : ℝ) (hε : 0 < ε₀) (hε' : ε₀ ≤ 1 / 20) :
    ∃ δ > 0, ∃ ε > 0, ∃ η > 0,
      (1 + δ) * (29 / 100 - 341 / 2500 * ε₀) + ε + η ≤ theta1 ε₀ := by
  refine ⟨ε₀ / 200, by positivity, ε₀ / 1000, by positivity, ε₀ / 1000, by positivity, ?_⟩
  unfold theta1
  nlinarith [mul_pos hε hε]

/-! ## Exponents in the proof of Lemma `lem:HB2` -/

/-- The identity `2(a+k₁)/(ak₂+k₁) = 2/k₂ + 2k₁(k₂-1)/(k₂(ak₂+k₁))`. -/
theorem hb2_identity (a k₁ k₂ : ℕ) (ha : 1 ≤ a) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    (2 * ((a : ℝ) + k₁)) / (a * k₂ + k₁) =
      2 / k₂ + 2 * k₁ * ((k₂ : ℝ) - 1) / (k₂ * (a * k₂ + k₁)) := by
  have : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk₁
  have : (1 : ℝ) ≤ k₂ := by exact_mod_cast hk₂
  field_simp
  ring

/-- `2(a+k₁)/(ak₂+k₁) ≤ 2/k₂ + 2k₁/(ak₂)`. -/
theorem hb2_exp_le (a k₁ k₂ : ℕ) (ha : 1 ≤ a) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    (2 * ((a : ℝ) + k₁)) / (a * k₂ + k₁) ≤ 2 / k₂ + 2 * k₁ / (a * k₂) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hk₁' : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk₁
  have hk₂' : (1 : ℝ) ≤ k₂ := by exact_mod_cast hk₂
  have hpos : (0 : ℝ) < a * k₂ := by positivity
  have hrhs : 2 / (k₂ : ℝ) + 2 * k₁ / (a * k₂) = 2 * ((a : ℝ) + k₁) / (a * k₂) := by
    field_simp
  rw [hrhs]
  exact div_le_div_of_nonneg_left (by positivity) hpos (by linarith)

/-- `2/(ak₂+k₁) ≤ 2/(ak₂)`. -/
theorem hb2_coeff_le (a k₁ k₂ : ℕ) (ha : 1 ≤ a) (hk₂ : 1 ≤ k₂) :
    2 / ((a : ℝ) * k₂ + k₁) ≤ 2 / (a * k₂) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hk₂' : (1 : ℝ) ≤ k₂ := by exact_mod_cast hk₂
  have hpos : (0 : ℝ) < a * k₂ := by positivity
  have hk₁ : (0 : ℝ) ≤ k₁ := by positivity
  exact div_le_div_of_nonneg_left (by norm_num) hpos (by linarith)

/-- With `a = ⌈2(k₁+1)/(k₂ ε)⌉`, `a ≥ 1` and both excesses `2k₁/(ak₂)` and `2/(ak₂)`
are `≤ ε`. -/
theorem hb2_choice (k₁ k₂ : ℕ) (hk₂ : 1 ≤ k₂) (ε : ℝ) (hε : 0 < ε) :
    let a := ⌈2 * ((k₁ : ℝ) + 1) / (k₂ * ε)⌉₊
    1 ≤ a ∧ 2 * (k₁ : ℝ) / (a * k₂) ≤ ε ∧ 2 / ((a : ℝ) * k₂) ≤ ε := by
  intro a
  have hk₂' : (1 : ℝ) ≤ k₂ := by exact_mod_cast hk₂
  have hk₁' : (0 : ℝ) ≤ k₁ := by positivity
  have hA : 0 < 2 * ((k₁ : ℝ) + 1) / (k₂ * ε) := by positivity
  have hle : 2 * ((k₁ : ℝ) + 1) / (k₂ * ε) ≤ a := Nat.le_ceil _
  have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.2 (by
    intro h0; simp only [a] at h0; rw [Nat.ceil_eq_zero] at h0; linarith)
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have hpos : (0 : ℝ) < a * k₂ := by positivity
  -- `a k₂ ε ≥ 2(k₁+1)`
  have key : 2 * ((k₁ : ℝ) + 1) ≤ a * k₂ * ε := by
    rw [div_le_iff₀ (by positivity)] at hle; linarith
  refine ⟨ha1, ?_, ?_⟩
  · rw [div_le_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

/-- Consequence: for every `ε > 0` there is `a ≥ 1` with
`2(a+k₁)/(ak₂+k₁) ≤ 2/k₂ + ε` and `2/(ak₂+k₁) ≤ ε`, i.e. the bound of Lemma `lem:HB2`
is `≪ X^{2/k₂+ε} ‖G‖^ε` (for `X, ‖G‖ ≥ 1`). -/
theorem hb2_exponent (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℕ, 1 ≤ a ∧ (2 * ((a : ℝ) + k₁)) / (a * k₂ + k₁) ≤ 2 / k₂ + ε ∧
      2 / ((a : ℝ) * k₂ + k₁) ≤ ε := by
  obtain ⟨ha, h1, h2⟩ := hb2_choice k₁ k₂ hk₂ ε hε
  refine ⟨_, ha, ?_, ?_⟩
  · exact le_trans (hb2_exp_le _ k₁ k₂ ha hk₁ hk₂) (by linarith)
  · exact le_trans (hb2_coeff_le _ k₁ k₂ ha hk₂) h2

end Sylvester
