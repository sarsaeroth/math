import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Gaussian binomial coefficients and the `q`-binomial theorem

Auxiliary file for `Jacobi`: triangular numbers `tri`, finite Euler products
`eulerProd n = (q;q)_n`, Gaussian binomials `gauss j k = [j+k choose j]_q` (by `q`-Pascal), the
product formula `gauss j k * (q;q)_j * (q;q)_k = (q;q)_{j+k}`, and the homogeneous `q`-binomial
theorem in `(ℤ⟦X⟧)[z]`.
-/
open PowerSeries Finset

namespace Ramanujan

/-! ### Triangular numbers -/

/-- `tri j = 0 + 1 + ⋯ + (j - 1) = j (j - 1) / 2`. -/
def tri (j : ℕ) : ℕ := ∑ i ∈ range j, i

@[simp] lemma tri_zero : tri 0 = 0 := rfl

lemma tri_succ (j : ℕ) : tri (j + 1) = tri j + j := sum_range_succ _ _

lemma tri_add (a b : ℕ) : tri (a + b) = tri a + tri b + a * b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← add_assoc, tri_succ, ih, tri_succ]; ring

lemma two_mul_tri_add (d : ℕ) : 2 * tri d + d = d * d := by
  induction d with
  | zero => simp
  | succ d ih => rw [tri_succ]; nlinarith [ih]

lemma tri_succ_eq (m : ℕ) : tri (m + 1) = m * (m + 1) / 2 := by
  have h := two_mul_tri_add (m + 1)
  symm
  apply Nat.div_eq_of_eq_mul_left (by norm_num)
  nlinarith [h]

lemma le_tri_succ (a : ℕ) : a ≤ tri (a + 1) := by
  rw [tri_succ]; omega

lemma tri_succ_strictMono : StrictMono fun a ↦ tri (a + 1) :=
  strictMono_nat_of_lt_succ fun a ↦ by
    change tri (a + 1) < tri (a + 1 + 1)
    rw [tri_succ (a + 1)]; omega

lemma tri_succ_injective : Function.Injective fun a ↦ tri (a + 1) :=
  tri_succ_strictMono.injective

/-! ### Finite Euler products and Gaussian binomials -/

/-- The finite Euler product `(q;q)_n = ∏_{i<n} (1 - X^{i+1})`. -/
noncomputable def eulerProd (n : ℕ) : ℤ⟦X⟧ := ∏ i ∈ range n, (1 - X ^ (i + 1))

@[simp] lemma eulerProd_zero : eulerProd 0 = 1 := by simp [eulerProd]

lemma eulerProd_succ (n : ℕ) : eulerProd (n + 1) = eulerProd n * (1 - X ^ (n + 1)) :=
  prod_range_succ _ _

lemma constantCoeff_eulerProd (n : ℕ) : constantCoeff (eulerProd n) = 1 := by
  simp [eulerProd, map_prod]

lemma eulerProd_ne_zero (n : ℕ) : eulerProd n ≠ 0 := by
  intro h
  have := constantCoeff_eulerProd n
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- Gaussian binomial coefficient `gauss j k = [j + k choose j]_q`, as a power series. -/
noncomputable def gauss : ℕ → ℕ → ℤ⟦X⟧
  | 0, _ => 1
  | _ + 1, 0 => 1
  | j + 1, k + 1 => gauss j (k + 1) + X ^ (j + 1) * gauss (j + 1) k

@[simp] lemma gauss_zero_left (k : ℕ) : gauss 0 k = 1 := by
  simp [gauss]

@[simp] lemma gauss_succ_zero (j : ℕ) : gauss (j + 1) 0 = 1 := by
  simp [gauss]

lemma gauss_succ_succ (j k : ℕ) :
    gauss (j + 1) (k + 1) = gauss j (k + 1) + X ^ (j + 1) * gauss (j + 1) k := by
  simp [gauss]

@[simp] lemma gauss_zero_right (j : ℕ) : gauss j 0 = 1 := by
  cases j <;> simp

lemma gauss_mul_eulerProd (j k : ℕ) :
    gauss j k * eulerProd j * eulerProd k = eulerProd (j + k) := by
  induction j generalizing k with
  | zero => simp
  | succ j ihj =>
    induction k with
    | zero => simp
    | succ k ihk =>
      have h1 := ihj (k + 1)
      have h2 := ihk
      rw [eulerProd_succ k, show j + (k + 1) = j + 1 + k by ring] at h1
      rw [eulerProd_succ j] at h2
      rw [gauss_succ_succ, eulerProd_succ j, eulerProd_succ k,
        show j + 1 + (k + 1) = j + 1 + k + 1 by ring, eulerProd_succ (j + 1 + k)]
      linear_combination (1 - X ^ (j + 1)) * h1 + X ^ (j + 1) * (1 - X ^ (k + 1)) * h2

lemma gauss_comm (j k : ℕ) : gauss j k = gauss k j := by
  have h1 := gauss_mul_eulerProd j k
  have h2 := gauss_mul_eulerProd k j
  rw [add_comm k j] at h2
  have hne : eulerProd j * eulerProd k ≠ 0 :=
    mul_ne_zero (eulerProd_ne_zero j) (eulerProd_ne_zero k)
  apply mul_right_cancel₀ hne
  linear_combination h1 - h2

/-- `q`-Pascal recursion in a uniform form, valid whenever `j + k ≠ 0`. -/
lemma gauss_eq_ite (j k : ℕ) (h : j + k ≠ 0) :
    gauss j k = (if j = 0 then 0 else gauss (j - 1) k) +
      (if k = 0 then 0 else X ^ j * gauss j (k - 1)) := by
  rcases j with _ | j <;> rcases k with _ | k
  · simp at h
  · simp
  · simp
  · simp [gauss_succ_succ]

/-! ### The `q`-binomial theorem -/

section qbinom

local notation "PC" => (Polynomial.C : ℤ⟦X⟧ →+* Polynomial ℤ⟦X⟧)
local notation "q" => (PowerSeries.X : ℤ⟦X⟧)

/-- Homogeneous `q`-binomial theorem in `(ℤ⟦X⟧)[z]`. -/
theorem qbinom (M : ℕ) (u v : Polynomial ℤ⟦X⟧) :
    ∏ i ∈ range M, (v + u * PC (q ^ i)) =
      ∑ p ∈ antidiagonal M, PC (gauss p.1 p.2) * PC q ^ tri p.1 * u ^ p.1 * v ^ p.2 := by
  induction M generalizing u with
  | zero => simp
  | succ M ih =>
    rw [prod_range_succ', pow_zero, map_one, mul_one]
    have hf : ∀ i ∈ range M, v + u * PC (q ^ (i + 1)) = v + (u * PC q) * PC (q ^ i) := by
      intro i _
      rw [pow_succ, map_mul]; ring
    rw [prod_congr rfl hf, ih (u * PC q)]
    -- expand the right-hand side using the uniform Pascal rule
    have hR : ∀ p ∈ antidiagonal (M + 1),
        PC (gauss p.1 p.2) * PC q ^ tri p.1 * u ^ p.1 * v ^ p.2 =
          (if p.1 = 0 then 0 else PC (gauss (p.1 - 1) p.2) * PC q ^ tri p.1 *
            u ^ p.1 * v ^ p.2) +
          (if p.2 = 0 then 0 else PC (q ^ p.1 * gauss p.1 (p.2 - 1)) *
            PC q ^ tri p.1 * u ^ p.1 * v ^ p.2) := by
      intro p hp
      rw [mem_antidiagonal] at hp
      rw [gauss_eq_ite p.1 p.2 (by omega)]
      split_ifs <;> simp only [map_add, map_zero, add_mul, zero_mul, zero_add, add_zero]
    have hA : ∑ p ∈ antidiagonal (M + 1), (if p.1 = 0 then 0 else
          PC (gauss (p.1 - 1) p.2) * PC q ^ tri p.1 * u ^ p.1 * v ^ p.2) =
        ∑ p ∈ antidiagonal M, PC (gauss p.1 p.2) * PC q ^ tri (p.1 + 1) * u ^ (p.1 + 1) *
          v ^ p.2 := by
      rw [Nat.sum_antidiagonal_succ]; simp
    have hB : ∑ p ∈ antidiagonal (M + 1), (if p.2 = 0 then 0 else
          PC (q ^ p.1 * gauss p.1 (p.2 - 1)) * PC q ^ tri p.1 * u ^ p.1 * v ^ p.2) =
        ∑ p ∈ antidiagonal M, PC (q ^ p.1 * gauss p.1 p.2) * PC q ^ tri p.1 * u ^ p.1 *
          v ^ (p.2 + 1) := by
      rw [Nat.sum_antidiagonal_succ']; simp
    conv_rhs => rw [sum_congr rfl hR, sum_add_distrib, hA, hB]
    rw [add_comm v u, mul_add, sum_mul, sum_mul]
    refine congrArg₂ (· + ·) (sum_congr rfl fun p _ ↦ ?_) (sum_congr rfl fun p _ ↦ ?_)
    · rw [tri_succ]; ring
    · rw [map_mul, map_pow]; ring

end qbinom

end Ramanujan
