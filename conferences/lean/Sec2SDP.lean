import Mathlib

/-! Section 2 (sec2_sdp) exact claims.
  * `interp_one`: averaging over one omitted sign: Q_A(x,+1) + Q_A(x,-1) = 2 Q_{A'}(x)  (zero diagonal).
  * `interp_abs`: hence |Q_{A'}(x)| ≤ max over the two extensions (gives M(A_S) ≤ M(A) by induction).
  * `sq_diag`: (A*A)_ii = n - 1 for admissible A.
  * `tensor_square`: the tensor-square obstruction  Σ B(p,q) x_p x_q ≥ n^3 - n^2  for x = vec T.
-/

open Finset BigOperators

namespace Quadratic.Sec2

/-- quadratic form without the 1/2 -/
def qf {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := ∑ i, ∑ j, A i j * x i * x j

/-- extend x by the value t at the new coordinate `none` -/
def ext {ι : Type*} (x : ι → ℝ) (t : ℝ) : Option ι → ℝ := fun o => o.elim t x

theorem interp_one {ι : Type*} [Fintype ι] (A : Matrix (Option ι) (Option ι) ℝ)
    (h0 : A none none = 0) (x : ι → ℝ) :
    qf A (ext x 1) + qf A (ext x (-1)) = 2 * qf (A.submatrix some some) x := by
  simp only [qf, ext, Fintype.sum_option, Option.elim, Matrix.submatrix_apply, h0, Finset.sum_add_distrib,
    mul_neg, neg_mul, mul_one, Finset.sum_neg_distrib]
  ring

theorem interp_abs {ι : Type*} [Fintype ι] (A : Matrix (Option ι) (Option ι) ℝ)
    (h0 : A none none = 0) (x : ι → ℝ) :
    |qf (A.submatrix some some) x| ≤ max |qf A (ext x 1)| |qf A (ext x (-1))| := by
  have h := interp_one A h0 x
  have h1 := abs_add_le (qf A (ext x 1)) (qf A (ext x (-1)))
  rw [h, abs_mul] at h1
  have := le_max_left |qf A (ext x 1)| |qf A (ext x (-1))|
  have := le_max_right |qf A (ext x 1)| |qf A (ext x (-1))|
  norm_num at h1
  linarith

theorem sq_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hd : ∀ i, A i i = 0)
    (hs : ∀ i j, A i j = A j i) (hpm : ∀ i j, i ≠ j → A i j ^ 2 = 1) (i : Fin n) :
    (A * A) i i = (n : ℝ) - 1 := by
  rw [Matrix.mul_apply]
  have : ∀ j, A i j * A j i = if j = i then 0 else 1 := by
    intro j
    split_ifs with h
    · subst h; simp [hd]
    · rw [← hs i j, ← pow_two]; exact hpm i j (Ne.symm h)
  simp_rw [this]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.filter_ne' Finset.univ i, Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp [Finset.card_univ, Fintype.card_fin]
  rcases n with _ | n
  · exact (Fin.elim0 i)
  · simp

/-- Tensor square: B = T⊗T with diagonal removed, x = vec T. -/
theorem tensor_square {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (hs : ∀ i j, T i j = T j i)
    (hpm : ∀ i j, T i j ^ 2 = 1) :
    ((n : ℝ) ^ 3 - (n : ℝ) ^ 2) ≤
      ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
        (if p = q then 0 else T p.1 q.1 * T p.2 q.2) * T p.1 p.2 * T q.1 q.2 := by
  -- split off the diagonal
  have hsplit : ∀ p q : Fin n × Fin n,
      (if p = q then 0 else T p.1 q.1 * T p.2 q.2) * T p.1 p.2 * T q.1 q.2
        = T p.1 q.1 * T p.2 q.2 * T p.1 p.2 * T q.1 q.2
          - (if p = q then T p.1 q.1 * T p.2 q.2 * T p.1 p.2 * T q.1 q.2 else 0) := by
    intro p q; split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  -- diagonal part = (tr T)^2 ≤ n^2
  have hdiag : ∑ p : Fin n × Fin n, T p.1 p.1 * T p.2 p.2 * T p.1 p.2 * T p.1 p.2 ≤ (n : ℝ) ^ 2 := by
    have : ∀ p : Fin n × Fin n, T p.1 p.1 * T p.2 p.2 * T p.1 p.2 * T p.1 p.2 ≤ 1 := by
      intro p
      have h1 := hpm p.1 p.1; have h2 := hpm p.2 p.2; have h3 := hpm p.1 p.2
      have : T p.1 p.1 * T p.2 p.2 * T p.1 p.2 * T p.1 p.2 = T p.1 p.1 * T p.2 p.2 := by
        rw [mul_assoc, ← pow_two, h3, mul_one]
      rw [this]
      nlinarith [sq_nonneg (T p.1 p.1 - T p.2 p.2)]
    calc _ ≤ ∑ _p : Fin n × Fin n, (1 : ℝ) := Finset.sum_le_sum (fun p _ => this p)
      _ = (n : ℝ) ^ 2 := by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
  -- main part = Σ_{i,b} S_ib^2 ≥ Σ_i S_ii^2 = n^3
  set S : Fin n → Fin n → ℝ := fun i b => ∑ a, T i a * T a b with hS
  have step1 : ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, T p.1 q.1 * T p.2 q.2 * T p.1 p.2 * T q.1 q.2
      = ∑ i, ∑ a, ∑ j, ∑ b, T i j * T a b * T i a * T j b := by
    simp only [Fintype.sum_prod_type]
  have step2 : ∑ i, ∑ b, S i b ^ 2 = ∑ i, ∑ b, ∑ a, ∑ j, T i a * T a b * (T i j * T j b) := by
    simp only [hS, pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hmain : ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, T p.1 q.1 * T p.2 q.2 * T p.1 p.2 * T q.1 q.2
      = ∑ i, ∑ b, S i b ^ 2 := by
    rw [step1, step2]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : ∀ a, ∑ j, ∑ b, T i j * T a b * T i a * T j b = ∑ b, ∑ j, T i a * T a b * (T i j * T j b) := by
      intro a; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [e1]
    exact Finset.sum_comm
  have hSii : ∀ i, S i i = n := by
    intro i
    simp only [hS]
    have : ∀ a, T i a * T a i = 1 := fun a => by rw [hs a i, ← pow_two, hpm]
    simp [this, Finset.card_univ, Fintype.card_fin]
  have hlow : (n : ℝ) ^ 3 ≤ ∑ i, ∑ b, S i b ^ 2 := by
    calc (n : ℝ) ^ 3 = ∑ i : Fin n, S i i ^ 2 := by
            simp [hSii, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ ∑ i, ∑ b, S i b ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact Finset.single_le_sum (f := fun b => S i b ^ 2) (fun b _ => sq_nonneg _)
              (Finset.mem_univ i)
  rw [hmain]
  linarith

/-- Block Hadamard: H_{(i,a),(j,b)} = s_ij (U_i)_{a j} (U_j)_{b i} squares to m^2 I. -/
theorem block_hadamard {m : ℕ} (U : Fin m → Matrix (Fin m) (Fin m) ℝ)
    (hcol : ∀ j i k, ∑ b, U j b i * U j b k = if i = k then (m : ℝ) else 0)
    (hrow : ∀ i a c, ∑ j, U i a j * U i c j = if a = c then (m : ℝ) else 0)
    (s : Matrix (Fin m) (Fin m) ℝ) (hs : ∀ i j, s i j = s j i) (hs2 : ∀ i j, s i j ^ 2 = 1)
    (i a k c : Fin m) :
    ∑ j, ∑ b, (s i j * U i a j * U j b i) * (s j k * U j b k * U k c j)
      = if i = k ∧ a = c then (m : ℝ) ^ 2 else 0 := by
  have inner : ∀ j, ∑ b, (s i j * U i a j * U j b i) * (s j k * U j b k * U k c j)
      = s i j * s j k * U i a j * U k c j * (if i = k then (m : ℝ) else 0) := by
    intro j
    rw [← hcol j i k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp_rw [inner]
  by_cases hik : i = k
  · subst hik
    simp only [ite_true, true_and]
    have : ∀ j, s i j * s j i * U i a j * U i c j * (m : ℝ) = (m : ℝ) * (U i a j * U i c j) := by
      intro j; rw [← hs i j, ← pow_two, hs2]; ring
    simp_rw [this, ← Finset.mul_sum, hrow]
    split_ifs <;> ring
  · simp [hik]

/-- Boolean eigenvector of the block Hadamard matrix for an involution π. -/
theorem block_hadamard_eig {m : ℕ} (U : Fin m → Matrix (Fin m) (Fin m) ℝ)
    (hcol : ∀ j i k, ∑ b, U j b i * U j b k = if i = k then (m : ℝ) else 0)
    (s : Matrix (Fin m) (Fin m) ℝ) (π : Fin m → Fin m) (hπ : ∀ i, π (π i) = i)
    (t : Fin m → ℝ) (ht : ∀ i, t i = s i (π i) * t (π i)) (i a : Fin m) :
    ∑ j, ∑ b, (s i j * U i a j * U j b i) * (t j * U j b (π j)) = (m : ℝ) * (t i * U i a (π i)) := by
  have inner : ∀ j, ∑ b, (s i j * U i a j * U j b i) * (t j * U j b (π j))
      = s i j * U i a j * t j * (if j = π i then (m : ℝ) else 0) := by
    intro j
    have hiff : (i = π j) ↔ (j = π i) := ⟨fun h => by rw [h, hπ], fun h => by rw [h, hπ]⟩
    rw [show (if j = π i then (m : ℝ) else 0) = (if i = π j then (m : ℝ) else 0) by
      simp only [hiff], ← hcol j i (π j), Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp_rw [inner]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [ht i]; ring

end Quadratic.Sec2
