import Mathlib

/-! R_cut track (work/rcut/notes.md): exact scalar lemmas behind Theorems G and U.
  * `g_le` / `g_sq_le` / `g_ge`: the spectral function g(μ) = max(μ, 1/2) satisfies
      μ ≤ g(μ) ≤ (1+μ²)/2 and g(μ)² ≤ μ² + 1/4   (μ ≥ 0).  With (A²)_ii = d these give diag g(A) ≤ 1 and
      Σ_{j≠i} g(A)_ij² ≤ 1.
  * `offdiag_le_half`: a 2×2 principal minor of G ⪰ ½I with diagonal ≤ 1 has |G_ij| ≤ 1/2.
  * `abs_sub_sin_le`: |x − sin x| ≤ |x|³/6.
  * `margin_alpha`: 1 − (0.93)π/4 − (π³/48)(0.93)³(1/2) > 0   (Theorem U with α = 0.93).
  * `margin_one`: 1 − π/4 − (π³/48)·0.33 > 0                 (Theorem G with κ ≤ 0.33).
  * `pos_part_sq_add_le`, `row_cubic_le`, `margin_row`: the unconditional κ ≤ 0.2723 bound and its margin
    (main theorem: R_cut(A) ≥ n√d/2 for every admissible A).
  * `lift_threshold`: L ≤ r + L/s, s > 1, r < (1 − 1/s)/2  ⇒  L < 1/2   (s = √n; §C of notes).
-/

namespace Quadratic.Rcut
open Real

theorem g_ge (μ : ℝ) : μ ≤ max μ (1/2) := le_max_left _ _

theorem g_le (μ : ℝ) : max μ (1/2) ≤ (1 + μ ^ 2) / 2 := by
  rcases le_total μ (1/2) with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg μ]
  · rw [max_eq_left h]; nlinarith [sq_nonneg (μ - 1)]

theorem g_sq_le (μ : ℝ) : (max μ (1/2)) ^ 2 ≤ μ ^ 2 + 1/4 := by
  rcases le_total μ (1/2) with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg μ]
  · rw [max_eq_left h]; nlinarith

theorem offdiag_le_half (a b c : ℝ) (ha : a ≤ 1) (hb : b ≤ 1)
    (h₁ : 1 ≤ a + b - 2 * c) (h₂ : 1 ≤ a + b + 2 * c) : |c| ≤ 1/2 := by
  rw [abs_le]; constructor <;> linarith

theorem sub_sin_nonneg_le {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x - sin x ∧ x - sin x ≤ x ^ 3 / 6 := by
  rcases hx.lt_or_eq with h | h
  · exact ⟨by linarith [sin_lt h], by linarith [sin_gt_sub_cube h]⟩
  · subst h; simp

theorem abs_sub_sin_le (x : ℝ) : |x - sin x| ≤ |x| ^ 3 / 6 := by
  rcases le_total 0 x with h | h
  · obtain ⟨h1, h2⟩ := sub_sin_nonneg_le h
    rw [abs_of_nonneg h1, abs_of_nonneg h]; exact h2
  · obtain ⟨h1, h2⟩ := sub_sin_nonneg_le (neg_nonneg.mpr h)
    have e : x - sin x = -(-x - sin (-x)) := by rw [sin_neg]; ring
    rw [e, abs_neg, abs_of_nonneg h1, abs_of_nonpos h]; exact h2

theorem pi_cube_lt : π ^ 3 < 3.15 ^ 3 := by
  have := pi_lt_d2; have := pi_pos; gcongr

theorem margin_alpha : 0 < 1 - 0.93 * π / 4 - π ^ 3 / 48 * 0.93 ^ 3 * (1/2) := by
  have h1 := pi_lt_d2; have h3 := pi_cube_lt; norm_num at *; nlinarith

theorem pi_cube_lt' : π ^ 3 < 3.1416 ^ 3 := by
  have := pi_lt_d4; have := pi_pos; gcongr

theorem margin_one : 0 < 1 - π / 4 - π ^ 3 / 48 * 0.33 := by
  have h1 := pi_lt_d4; have h3 := pi_cube_lt'; norm_num at *; nlinarith

theorem lift_threshold (L r s : ℝ) (hs : 1 < s) (hL : L ≤ r + L / s) (hr : r < (1 - 1 / s) / 2) :
    L < 1/2 := by
  have hs0 : 0 < s := by linarith
  have h1 : L * (1 - 1/s) ≤ r := by
    have : L / s = L * (1/s) := by ring
    nlinarith
  have hpos : 0 < 1 - 1/s := by
    have : 1/s < 1 := by rw [div_lt_one hs0]; exact hs
    linarith
  by_contra hcon; push Not at hcon
  nlinarith

/-- (μ−½)₊² + (μ−½)₊ ≤ μ² for μ ≥ 0; summed against the spectral measure of e_i (with E μ² = 1) this gives
  Σ_{j≠i} G_ij² ≤ 1 − t_i − t_i², t_i = G_ii − 1/2. -/
theorem pos_part_sq_add_le (μ : ℝ) (hμ : 0 ≤ μ) :
    (max (μ - 1/2) 0) ^ 2 + max (μ - 1/2) 0 ≤ μ ^ 2 := by
  rcases le_total μ (1/2) with h | h
  · rw [max_eq_right (by linarith)]
    have : (0:ℝ) ≤ μ ^ 2 := sq_nonneg μ
    linarith [show ((0:ℝ)) ^ 2 = 0 by norm_num]
  · rw [max_eq_left (by linarith)]
    have e : (μ - 1/2) ^ 2 + (μ - 1/2) = μ ^ 2 - 1/4 := by ring
    linarith

/-- The row bound: if m² ≤ t/2 (|G_ij| ≤ √(t_i t_j), t_j ≤ 1/2) and s ≤ 1 − t − t², then m·s ≤ 0.2723
  (via (m s)² ≤ (t/2)(1−t)² ≤ 2/27, since 2/27 − (t/2)(1−t)² = (1−3t)²(4−3t)/54). -/
theorem row_cubic_le (t m s : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1/2) (hm0 : 0 ≤ m) (hs0 : 0 ≤ s)
    (hm : m ^ 2 ≤ t / 2) (hs : s ≤ 1 - t - t ^ 2) : m * s ≤ 0.2723 := by
  have hs' : s ≤ 1 - t := by linarith [sq_nonneg t]
  have key : t / 2 * (1 - t) ^ 2 ≤ 2 / 27 := by
    have h4 : 0 ≤ 4 - 3 * t := by linarith
    have hp : 0 ≤ (1 - 3 * t) ^ 2 * (4 - 3 * t) / 54 :=
      div_nonneg (mul_nonneg (sq_nonneg _) h4) (by norm_num)
    have e : 2 / 27 - t / 2 * (1 - t) ^ 2 = (1 - 3 * t) ^ 2 * (4 - 3 * t) / 54 := by ring
    linarith
  have h2 : (m * s) ^ 2 ≤ 2 / 27 := by
    calc (m * s) ^ 2 = m ^ 2 * s ^ 2 := by ring
      _ ≤ (t / 2) * (1 - t) ^ 2 := by
          apply mul_le_mul hm (pow_le_pow_left₀ hs0 hs' 2) (sq_nonneg _) (by linarith)
      _ ≤ 2 / 27 := key
  have hms : 0 ≤ m * s := mul_nonneg hm0 hs0
  by_contra hc
  have hc' : (0.2723:ℝ) < m * s := lt_of_not_ge hc
  have : (0.2723:ℝ) ^ 2 < (m * s) ^ 2 := by
    exact pow_lt_pow_left₀ hc' (by norm_num) (by norm_num)
  norm_num at this
  linarith

/-- Main theorem margin with κ ≤ 0.2723 (unconditional, by `row_cubic_le`): 1 − π/4 − (π³/48)·0.2723 > 0. -/
theorem margin_row : 0 < 1 - π / 4 - π ^ 3 / 48 * 0.2723 := by
  have h1 := pi_lt_d2; have h3 := pi_cube_lt; norm_num at *; nlinarith

end Quadratic.Rcut
