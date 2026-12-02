import Gauss

/-!
# A finite form of Jacobi's identity

Specialising the `q`-binomial theorem (`Gauss`) gives a finite triple
product; differentiating in `z` at `z = -1` gives
$$ (q;q)_n^2 = \sum_{a=0}^{n} (-1)^a (2a+1) q^{a(a+1)/2} \binom{2n+1}{n-a}_q . $$
-/

open PowerSeries Finset

namespace Ramanujan

section qbinom

local notation "PC" => (Polynomial.C : ℤ⟦X⟧ →+* Polynomial ℤ⟦X⟧)
local notation "q" => (PowerSeries.X : ℤ⟦X⟧)

/-! ### A finite form of the triple product, and the finite Jacobi identity -/

/-- The exponent `tri n + n + n²` of the power of `q` produced by the homogenisation. -/
def cexp (n : ℕ) : ℕ := tri n + n + n * n

lemma prod_left (n : ℕ) :
    ∏ i ∈ range n, (PC (q ^ n) + Polynomial.X * PC (q ^ i)) =
      PC (q ^ tri n) * ∏ i ∈ range n, (PC (q ^ (i + 1)) + Polynomial.X) := by
  rw [← prod_range_reflect (fun i ↦ PC (q ^ n) + Polynomial.X * PC (q ^ i)) n]
  have h : ∀ j ∈ range n, PC (q ^ n) + Polynomial.X * PC (q ^ (n - 1 - j)) =
      PC (q ^ (n - 1 - j)) * (PC (q ^ (j + 1)) + Polynomial.X) := by
    intro j hj
    rw [mem_range] at hj
    rw [show q ^ n = q ^ (n - 1 - j) * q ^ (j + 1) by rw [← pow_add]; congr 1; omega,
      map_mul]
    ring
  rw [prod_congr rfl h, prod_mul_distrib, ← map_prod PC (fun j ↦ q ^ (n - 1 - j)),
    prod_pow_eq_pow_sum, sum_range_reflect (fun j ↦ j) n, tri]

lemma prod_right (n : ℕ) :
    ∏ i ∈ range n, (PC (q ^ n) + Polynomial.X * PC (q ^ (n + 1 + i))) =
      PC (q ^ (n * n)) * ∏ i ∈ range n, (1 + Polynomial.X * PC (q ^ (i + 1))) := by
  have h : ∀ i ∈ range n, PC (q ^ n) + Polynomial.X * PC (q ^ (n + 1 + i)) =
      PC (q ^ n) * (1 + Polynomial.X * PC (q ^ (i + 1))) := by
    intro i _
    rw [show n + 1 + i = n + (i + 1) by ring, pow_add, map_mul]
    ring
  rw [prod_congr rfl h, prod_mul_distrib, prod_const, card_range, ← map_pow, ← pow_mul]

/-- Finite triple product (with the factor `1 + z` made explicit). -/
theorem finite_triple (n : ℕ) :
    PC (q ^ cexp n) * ((Polynomial.X + 1) * ∏ i ∈ range n,
        ((PC (q ^ (i + 1)) + Polynomial.X) * (1 + Polynomial.X * PC (q ^ (i + 1))))) =
      ∑ p ∈ antidiagonal (2 * n + 1),
        PC (gauss p.1 p.2) * PC q ^ tri p.1 * Polynomial.X ^ p.1 * PC (q ^ n) ^ p.2 := by
  rw [← qbinom, show 2 * n + 1 = (n + 1) + n by ring, prod_range_add, prod_range_succ,
    prod_left, prod_right, prod_mul_distrib, cexp, pow_add, pow_add]
  simp only [map_mul]
  ring

lemma eval_neg_one_prod (n : ℕ) :
    ∏ i ∈ range n, ((q ^ (i + 1) + -1) * (1 + -1 * q ^ (i + 1))) =
      (-1) ^ n * eulerProd n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, ih, eulerProd_succ]; ring

/-- Differentiate the finite triple product in `z` and evaluate at `z = -1`. -/
theorem finite_triple_deriv (n : ℕ) :
    q ^ cexp n * ((-1) ^ n * eulerProd n ^ 2) =
      ∑ p ∈ antidiagonal (2 * n + 1),
        gauss p.1 p.2 * q ^ tri p.1 * (q ^ n) ^ p.2 * (p.1 : ℤ⟦X⟧) * (-1) ^ (p.1 - 1) := by
  have h := congrArg (fun r ↦ (Polynomial.derivative r).eval (-1)) (finite_triple n)
  have hl : ∀ r : Polynomial ℤ⟦X⟧, (Polynomial.derivative
      (PC (q ^ cexp n) * ((Polynomial.X + 1) * r))).eval (-1) = q ^ cexp n * r.eval (-1) := by
    intro r
    rw [show PC (q ^ cexp n) * ((Polynomial.X + 1) * r) =
      (Polynomial.X + 1) * (PC (q ^ cexp n) * r) by ring]
    simp [Polynomial.derivative_mul]
  rw [hl, Polynomial.eval_prod] at h
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one] at h
  rw [eval_neg_one_prod] at h
  rw [h, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [show PC (gauss p.1 p.2) * PC q ^ tri p.1 * Polynomial.X ^ p.1 * PC (q ^ n) ^ p.2 =
      PC (gauss p.1 p.2 * q ^ tri p.1 * (q ^ n) ^ p.2) * Polynomial.X ^ p.1 by
    simp only [map_mul, map_pow]; ring]
  rw [Polynomial.derivative_C_mul_X_pow]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

lemma sum_antidiagonal_pair {M : Type*} [AddCommMonoid M] (n : ℕ) (h : ℕ → ℕ → M) :
    ∑ p ∈ antidiagonal (2 * n + 1), h p.1 p.2 =
      ∑ a ∈ range (n + 1), (h (n - a) (n + 1 + a) + h (n + 1 + a) (n - a)) := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ h i j), Nat.succ_eq_add_one,
    show 2 * n + 1 + 1 = (n + 1) + (n + 1) by ring, sum_range_add, sum_add_distrib,
    ← sum_range_reflect (fun j ↦ h j (2 * n + 1 - j)) (n + 1)]
  congr 1
  · refine sum_congr rfl fun a ha ↦ ?_
    rw [mem_range] at ha
    rw [show n + 1 - 1 - a = n - a by omega, show 2 * n + 1 - (n - a) = n + 1 + a by omega]
  · refine sum_congr rfl fun a ha ↦ ?_
    rw [mem_range] at ha
    rw [show 2 * n + 1 - (n + 1 + a) = n - a by omega]

lemma exp_left (a d : ℕ) : tri d + (a + d) * (a + d + 1 + a) = cexp (a + d) + tri (a + 1) := by
  unfold cexp
  nlinarith [two_mul_tri_add d, two_mul_tri_add (a + d), two_mul_tri_add (a + 1)]

lemma exp_right (a d : ℕ) :
    tri (a + d + 1 + a) + (a + d) * d = cexp (a + d) + tri (a + 1) := by
  unfold cexp
  nlinarith [two_mul_tri_add (a + d + 1 + a), two_mul_tri_add (a + d), two_mul_tri_add (a + 1)]

/-- The coefficients `(-1)^a (2a+1)` of Jacobi's series. -/
def jacobiCoeff (a : ℕ) : ℤ := (-1) ^ a * (2 * a + 1)

lemma natCast_mul_neg_one_pow_pred (d : ℕ) :
    (d : ℤ⟦X⟧) * (-1) ^ (d - 1) = -((d : ℤ⟦X⟧) * (-1) ^ d) := by
  rcases d with _ | d
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

lemma pair_term (n a : ℕ) (ha : a < n + 1) :
    (gauss (n - a) (n + 1 + a) * q ^ tri (n - a) * (q ^ n) ^ (n + 1 + a) *
        ((n - a : ℕ) : ℤ⟦X⟧) * (-1) ^ (n - a - 1) +
      gauss (n + 1 + a) (n - a) * q ^ tri (n + 1 + a) * (q ^ n) ^ (n - a) *
        ((n + 1 + a : ℕ) : ℤ⟦X⟧) * (-1) ^ (n + 1 + a - 1)) =
      q ^ cexp n * ((-1) ^ n *
        (C (jacobiCoeff a) * q ^ tri (a + 1) * gauss (n - a) (n + 1 + a))) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = a + d := ⟨n - a, by omega⟩
  have hd : a + d - a = d := by omega
  rw [hd, gauss_comm (a + d + 1 + a) d]
  have e1 : q ^ tri d * (q ^ (a + d)) ^ (a + d + 1 + a) = q ^ cexp (a + d) * q ^ tri (a + 1) := by
    rw [← pow_mul, ← pow_add, ← pow_add, exp_left]
  have e2 : q ^ tri (a + d + 1 + a) * (q ^ (a + d)) ^ d = q ^ cexp (a + d) * q ^ tri (a + 1) := by
    rw [← pow_mul, ← pow_add, ← pow_add, exp_right]
  have hc : (C (jacobiCoeff a) : ℤ⟦X⟧) = (-1) ^ a * (2 * (a : ℤ⟦X⟧) + 1) := by
    simp [jacobiCoeff]
  have hs : ((-1 : ℤ⟦X⟧) ^ a) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hsign := natCast_mul_neg_one_pow_pred d
  rw [hc, show a + d + 1 + a - 1 = a + a + d by omega]
  set g := gauss d (a + d + 1 + a)
  push_cast
  linear_combination g * q ^ tri d * (q ^ (a + d)) ^ (a + d + 1 + a) * hsign -
    g * (d : ℤ⟦X⟧) * (-1) ^ d * e1 +
    g * ((a : ℤ⟦X⟧) + d + 1 + a) * (-1) ^ (a + a + d) * e2 +
    g * (q ^ cexp (a + d) * q ^ tri (a + 1)) * (-1) ^ d * (d : ℤ⟦X⟧) * hs

/-- **Finite Jacobi identity**:
`(q;q)_n² = ∑_{a=0}^{n} (-1)^a (2a+1) q^{a(a+1)/2} [2n+1 choose n-a]_q`. -/
theorem finite_jacobi (n : ℕ) :
    eulerProd n ^ 2 =
      ∑ a ∈ range (n + 1), C (jacobiCoeff a) * q ^ tri (a + 1) * gauss (n - a) (n + 1 + a) := by
  have h := finite_triple_deriv n
  rw [sum_antidiagonal_pair n (fun j k ↦
    gauss j k * q ^ tri j * (q ^ n) ^ k * (j : ℤ⟦X⟧) * (-1) ^ (j - 1))] at h
  rw [sum_congr rfl fun a ha ↦ pair_term n a (mem_range.mp ha), ← mul_sum, ← mul_sum] at h
  have h1 : (q ^ cexp n : ℤ⟦X⟧) ≠ 0 := pow_ne_zero _ X_ne_zero
  have h2 : ((-1) ^ n : ℤ⟦X⟧) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact mul_left_cancel₀ h2 (mul_left_cancel₀ h1 h)

end qbinom

end Ramanujan
