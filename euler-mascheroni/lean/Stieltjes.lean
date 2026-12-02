import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Stieltjes lattice for Gompertz's constant

Notes `directions/10c_restricted_pade.md` (Fact 1, Cor. 10c.1) and
`directions/16_fable_open_threads.md` (Prop. 16.6).

The Stieltjes (Padé) convergents of `δ = ∫₀^∞ e^{-t}/(1+t) dt` are `A n / B n`, where
`B 0 = 1, B 1 = 2, A 0 = 0, A 1 = 1` and both satisfy
`X (n+2) = 2(n+2) X (n+1) - (n+1)^2 X n`.
`S M = ∑_{k ≤ M} (-1)^k k!` is the partial sum of the Euler series `∑ (-1)^k k!`
(whose `p`-adic limit is `W_p`).

Main results.
* `det_eq` : `B n * A (n+1) - B (n+1) * A n = (n!)^2`.
* `form_eq` : the exact finite-`M` identity
  `B n * S M - A n = ∑_{k ≤ M} (-1)^k m n k + (-1)^(M+1) ρ n (M+1)`,
  with `m n k = (-1)^n k! · k(k-1)⋯(k-n+1)` (the Laguerre moments `L(t^k · n! L_n(t))`)
  and `ρ n K = L(t^K r_n)` (where `n! L_n(t) = B n + (1+t) r_n(t)`), given by a recurrence.
* `form_dvd` : `(n!)^2 ∣ B n * S M - A n` whenever `2n ≤ M + 1`.
* `lattice_iff` : for `2n + 1 ≤ M` and integers `q, p`,
  `(n!)^2 ∣ p - q * S M ↔ (q, p) ∈ ℤ (B n, A n) + ℤ (B (n+1), A (n+1))`.
-/

namespace EulerMascheroni.Stieltjes

open Finset Nat

/-- Denominators of the Stieltjes convergents of `δ`: `B n = n! L_n(-1)`. -/
def B : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | (n + 2) => 2 * ((n : ℤ) + 2) * B (n + 1) - ((n : ℤ) + 1) ^ 2 * B n

/-- Numerators of the Stieltjes convergents of `δ`. -/
def A : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (n + 2) => 2 * ((n : ℤ) + 2) * A (n + 1) - ((n : ℤ) + 1) ^ 2 * A n

/-- Partial sums of the Euler series: `S M = ∑_{k ≤ M} (-1)^k k!`. -/
def S (M : ℕ) : ℤ := ∑ k ∈ range (M + 1), (-1) ^ k * (k ! : ℤ)

/-- `m n k = (-1)^n k! · k(k-1)⋯(k-n+1) = L(t^k · n! L_n(t))`, where `L(t^j) = j!`. -/
noncomputable def m (n k : ℕ) : ℤ := (-1) ^ n * (k ! : ℤ) * (descPochhammer ℤ n).eval (k : ℤ)

/-- `ρ n K = L(t^K r_n)`, where `n! L_n(t) = B n + (1 + t) r_n(t)`. -/
noncomputable def ρ : ℕ → ℕ → ℤ
  | 0, _ => 0
  | 1, K => -(K ! : ℤ)
  | (n + 2), K => 2 * ((n : ℤ) + 2) * ρ (n + 1) K - m (n + 1) K - ((n : ℤ) + 1) ^ 2 * ρ n K

@[simp] lemma B_zero : B 0 = 1 := rfl
@[simp] lemma B_one : B 1 = 2 := rfl
lemma B_add_two (n : ℕ) :
    B (n + 2) = 2 * ((n : ℤ) + 2) * B (n + 1) - ((n : ℤ) + 1) ^ 2 * B n := rfl
@[simp] lemma A_zero : A 0 = 0 := rfl
@[simp] lemma A_one : A 1 = 1 := rfl
lemma A_add_two (n : ℕ) :
    A (n + 2) = 2 * ((n : ℤ) + 2) * A (n + 1) - ((n : ℤ) + 1) ^ 2 * A n := rfl
lemma ρ_add_two (n K : ℕ) :
    ρ (n + 2) K = 2 * ((n : ℤ) + 2) * ρ (n + 1) K - m (n + 1) K - ((n : ℤ) + 1) ^ 2 * ρ n K :=
  rfl

/-! ### (a) The determinant -/

/-- **Determinant (note 10c; note 16 §2.1).** `B_n A_{n+1} - B_{n+1} A_n = (n!)^2`. -/
theorem det_eq (n : ℕ) : B n * A (n + 1) - B (n + 1) * A n = ((n ! : ℕ) : ℤ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [B_add_two, A_add_two, Nat.factorial_succ]
    push_cast
    linear_combination ((n : ℤ) + 1) ^ 2 * ih

/-! ### (b) The finite-`M` identity and divisibility -/

lemma descPochhammer_eval_succ_left (n : ℕ) (x : ℤ) :
    (descPochhammer ℤ (n + 1)).eval (x + 1) = (x + 1) * (descPochhammer ℤ n).eval x := by
  rw [descPochhammer_succ_left]
  simp

/-- The three-term recurrence of the moments `m`, i.e. of the Laguerre polynomials
`P_{n+2} = (2n + 3 - t) P_{n+1} - (n+1)^2 P_n`. -/
lemma m_add_two (n k : ℕ) :
    m (n + 2) k = (2 * (n : ℤ) + 3) * m (n + 1) k - m (n + 1) (k + 1)
      - ((n : ℤ) + 1) ^ 2 * m n k := by
  simp only [m]
  have h1 : (descPochhammer ℤ (n + 1)).eval (k : ℤ)
      = (descPochhammer ℤ n).eval (k : ℤ) * ((k : ℤ) - n) := by
    rw [descPochhammer_succ_eval]
  have h2 : (descPochhammer ℤ (n + 2)).eval (k : ℤ)
      = (descPochhammer ℤ n).eval (k : ℤ) * ((k : ℤ) - n) * ((k : ℤ) - (n + 1)) := by
    rw [descPochhammer_succ_eval, h1]; push_cast; ring
  have h3 : (descPochhammer ℤ (n + 1)).eval (((k + 1 : ℕ) : ℤ))
      = ((k : ℤ) + 1) * (descPochhammer ℤ n).eval (k : ℤ) := by
    push_cast
    exact descPochhammer_eval_succ_left n k
  rw [h1, h2, h3, Nat.factorial_succ]
  push_cast
  ring

lemma m_zero_left (k : ℕ) : m 0 k = (k ! : ℤ) := by simp [m]

lemma m_one_left (k : ℕ) : m 1 k = -((k ! : ℤ) * k) := by simp [m]

lemma m_succ_zero (n : ℕ) : m (n + 1) 0 = 0 := by
  simp [m, descPochhammer_succ_left]

/-- **Exact finite-`M` identity** behind Prop. 16.6:
`B n S_M - A n = ∑_{k ≤ M} (-1)^k m n k + (-1)^(M+1) ρ n (M+1)`. -/
theorem form_eq (n M : ℕ) :
    B n * S M - A n
      = ∑ k ∈ range (M + 1), (-1) ^ k * m n k + (-1) ^ (M + 1) * ρ n (M + 1) := by
  induction n using Nat.twoStepInduction generalizing M with
  | zero => simp [S, m_zero_left, ρ]
  | one =>
    simp only [B_one, A_one, m_one_left, ρ]
    induction M with
    | zero => simp [S]
    | succ M ih =>
      rw [S, sum_range_succ, ← S, sum_range_succ]
      rw [Nat.factorial_succ (M + 1), Nat.factorial_succ M]
      rw [Nat.factorial_succ M] at ih
      push_cast at ih ⊢
      linear_combination ih
  | more n ih0 ih1 =>
    have h1 : ∑ k ∈ range (M + 1), (-1) ^ k * m (n + 2) k
        = (2 * (n : ℤ) + 3) * ∑ k ∈ range (M + 1), (-1) ^ k * m (n + 1) k
          - ∑ k ∈ range (M + 1), (-1) ^ k * m (n + 1) (k + 1)
          - ((n : ℤ) + 1) ^ 2 * ∑ k ∈ range (M + 1), (-1) ^ k * m n k := by
      simp only [m_add_two, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    have h2 : ∑ k ∈ range (M + 1), (-1) ^ k * m (n + 1) (k + 1)
        = -∑ k ∈ range (M + 1), (-1) ^ k * m (n + 1) k
          - (-1) ^ (M + 1) * m (n + 1) (M + 1) := by
      have e1 := sum_range_succ' (fun k => (-1 : ℤ) ^ k * m (n + 1) k) (M + 1)
      have e2 := sum_range_succ (fun k => (-1 : ℤ) ^ k * m (n + 1) k) (M + 1)
      rw [e1, m_succ_zero] at e2
      have e3 : ∑ k ∈ range (M + 1), (-1 : ℤ) ^ (k + 1) * m (n + 1) (k + 1)
          = -∑ k ∈ range (M + 1), (-1) ^ k * m (n + 1) (k + 1) := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun k _ => by ring
      rw [e3] at e2
      linear_combination -e2
    rw [B_add_two, A_add_two, ρ_add_two]
    linear_combination 2 * ((n : ℤ) + 2) * ih1 M - ((n : ℤ) + 1) ^ 2 * ih0 M - h1 + h2

lemma fact_sq_dvd_m (n k : ℕ) : ((n ! : ℕ) : ℤ) ^ 2 ∣ m n k := by
  rcases le_or_gt n k with h | h
  · have hd : (((n ! : ℕ) : ℤ)) ∣ (descPochhammer ℤ n).eval (k : ℤ) := by
      rw [descPochhammer_eval_eq_descFactorial]
      exact Int.natCast_dvd_natCast.mpr (Nat.factorial_dvd_descFactorial k n)
    have hk : (((n ! : ℕ) : ℤ)) ∣ (k ! : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.factorial_dvd_factorial h)
    rw [m, pow_two, mul_assoc]
    exact Dvd.dvd.mul_left (mul_dvd_mul hk hd) _
  · have : (descPochhammer ℤ n).eval (k : ℤ) = 0 := by
      rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_zero_iff_lt.mpr h]
      simp
    simp [m, this]

lemma fact_dvd_m (n K : ℕ) : (K ! : ℤ) ∣ m n K :=
  ⟨(-1) ^ n * (descPochhammer ℤ n).eval (K : ℤ), by rw [m]; ring⟩

lemma fact_dvd_ρ (n K : ℕ) : (K ! : ℤ) ∣ ρ n K := by
  induction n using Nat.twoStepInduction with
  | zero => simp [ρ]
  | one => simp [ρ]
  | more n ih0 ih1 =>
    rw [ρ_add_two]
    exact ((ih1.mul_left _).sub (fact_dvd_m _ _)).sub (ih0.mul_left _)

/-- **Divisibility (Fact 1 of note 10c, Prop. 16.6 at finite level).**
For `M ≥ 2n - 1`: `(n!)^2 ∣ B_n S_M - A_n`. -/
theorem form_dvd (n M : ℕ) (hM : 2 * n ≤ M + 1) :
    ((n ! : ℕ) : ℤ) ^ 2 ∣ B n * S M - A n := by
  rw [form_eq]
  refine dvd_add (dvd_sum fun k _ => (fact_sq_dvd_m n k).mul_left _) (Dvd.dvd.mul_left ?_ _)
  refine dvd_trans ?_ (fact_dvd_ρ n (M + 1))
  have h1 : n ! * n ! ∣ (n + n) ! := Nat.factorial_mul_factorial_dvd_factorial_add n n
  have h2 : (n + n) ! ∣ (M + 1) ! := Nat.factorial_dvd_factorial (by omega)
  rw [pow_two]
  exact_mod_cast h1.trans h2

/-! ### (c) The lattice -/

/-- **The Stieltjes lattice (Cor. 10c.1).** For `M ≥ 2n + 1` the lattice
`{(q, p) ∈ ℤ² : (n!)^2 ∣ p - q S_M}` has basis `(B_n, A_n), (B_{n+1}, A_{n+1})`. -/
theorem lattice_iff (n M : ℕ) (hM : 2 * n + 1 ≤ M) (q p : ℤ) :
    ((n ! : ℕ) : ℤ) ^ 2 ∣ p - q * S M ↔
      ∃ l μ : ℤ, q = l * B n + μ * B (n + 1) ∧ p = l * A n + μ * A (n + 1) := by
  have d0 := form_dvd n M (by omega)
  have d1' := form_dvd (n + 1) M (by omega)
  have hnn : ((n ! : ℕ) : ℤ) ^ 2 ∣ (((n + 1) ! : ℕ) : ℤ) ^ 2 :=
    pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr (Nat.factorial_dvd_factorial (by omega))) 2
  have d1 := hnn.trans d1'
  have hdet := det_eq n
  constructor
  · intro hc
    obtain ⟨l, hl⟩ : ((n ! : ℕ) : ℤ) ^ 2 ∣ q * A (n + 1) - p * B (n + 1) := by
      have : q * A (n + 1) - p * B (n + 1)
          = -q * (B (n + 1) * S M - A (n + 1)) - B (n + 1) * (p - q * S M) := by ring
      rw [this]
      exact (d1.mul_left _).sub (hc.mul_left _)
    obtain ⟨μ, hμ⟩ : ((n ! : ℕ) : ℤ) ^ 2 ∣ p * B n - q * A n := by
      have : p * B n - q * A n = q * (B n * S M - A n) + B n * (p - q * S M) := by ring
      rw [this]
      exact (d0.mul_left _).add (hc.mul_left _)
    have hN : ((n ! : ℕ) : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (Nat.factorial_pos n).ne')
    refine ⟨l, μ, ?_, ?_⟩
    · refine mul_left_cancel₀ hN ?_
      linear_combination (-1 : ℤ) * q * hdet + B n * hl + B (n + 1) * hμ
    · refine mul_left_cancel₀ hN ?_
      linear_combination (-1 : ℤ) * p * hdet + A n * hl + A (n + 1) * hμ
  · rintro ⟨l, μ, rfl, rfl⟩
    have : l * A n + μ * A (n + 1) - (l * B n + μ * B (n + 1)) * S M
        = -l * (B n * S M - A n) - μ * (B (n + 1) * S M - A (n + 1)) := by ring
    rw [this]
    exact (d0.mul_left _).sub (d1.mul_left _)

end EulerMascheroni.Stieltjes
