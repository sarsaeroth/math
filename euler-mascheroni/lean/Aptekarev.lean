import Mathlib.NumberTheory.Chebyshev
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import LinearFormsCriterion

/-!
# Aptekarev's theorem: `γ` or `δ` is irrational

Formalization of the blueprint `/home/peter/math/euler-mascheroni/directions/01_lean_blueprint.md`
(§3–§7): explicit linear forms in `1, e⁻¹, Ein(1)` (Rivoal 2012, Prop. 4 at `z = -1`), with
integer coefficients after multiplication by `lcm(1..n)`, positive, and decaying fast enough for
the elimination criterion `aptekarevStatement_of_linearForms` (`LinearFormsCriterion.lean`).
Main result: `EulerMascheroni.aptekarevStatement_holds : AptekarevStatement`.

Notation (all series converge absolutely, terms bounded by `1/m!`):
* `S a = ∑ₘ (-1)^m / (m! (m+a))`, `T a = ∑ₘ (-1)^m / (m! (m+a)²)` (`a ≥ 1`)
* `W k j = ∑ₘ (-1)^m / (m! (m+k+1)(m+j+1)) = ∫₀¹∫₀¹ e^{-uv} u^k v^j du dv`
* `p n j = (-1)^j C(n,j) C(n+j,j)`, `q n k = (-1)^k C(n,k) C(2n+k,n)`
* `I n = ∑_{j,k ≤ n} q n k · p n j · W k j = ∑ₘ (-1)^m/m! · ((m+2n)!/(m+3n+1)!)²`.
-/

namespace EulerMascheroni.Rivoal

open Real Filter Topology Finset Nat

/-! ### §3 The base series `S` and `T` -/

noncomputable def S (a : ℕ) : ℝ := ∑' m : ℕ, (-1 : ℝ) ^ m / m ! * ((m : ℝ) + a)⁻¹
noncomputable def T (a : ℕ) : ℝ := ∑' m : ℕ, (-1 : ℝ) ^ m / m ! * (((m : ℝ) + a) ^ 2)⁻¹

/-- `τ k = ∑_{i ≤ k} k!/i!`, so that `S (k+1) = k! - τ k · e⁻¹`. -/
def tau : ℕ → ℤ
  | 0 => 1
  | k + 1 => (k + 1) * tau k + 1

/-- Integer sequences with `T (k+1) = k! · Ein(1) + μ k + ν k · e⁻¹`. -/
def mu : ℕ → ℤ
  | 0 => 0
  | k + 1 => (k + 1) * mu k - k !

def nu : ℕ → ℤ
  | 0 => 0
  | k + 1 => (k + 1) * nu k + tau k

lemma summable_one_div_factorial : Summable (fun m : ℕ => 1 / (m ! : ℝ)) := by
  simpa using Real.summable_pow_div_factorial 1

lemma hasSum_exp_neg_one : HasSum (fun m : ℕ => (-1 : ℝ) ^ m / m !) (exp (-1)) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)
  rwa [← Real.exp_eq_exp_ℝ] at h

lemma summable_alt_mul {g : ℕ → ℝ} (hg : ∀ m, |g m| ≤ 1) :
    Summable (fun m : ℕ => (-1 : ℝ) ^ m / m ! * g m) := by
  refine Summable.of_norm_bounded summable_one_div_factorial fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
  calc 1 / (m ! : ℝ) * |g m| ≤ 1 / (m ! : ℝ) * 1 := by gcongr; exact hg m
    _ = 1 / m ! := mul_one _

lemma hasSum_S (a : ℕ) (ha : 1 ≤ a) :
    HasSum (fun m : ℕ => (-1 : ℝ) ^ m / m ! * ((m : ℝ) + a)⁻¹) (S a) := by
  refine (summable_alt_mul fun m => ?_).hasSum
  have h1 : (1 : ℝ) ≤ (m : ℝ) + a := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rw [abs_inv, abs_of_pos (by linarith)]
  exact inv_le_one_of_one_le₀ h1

lemma hasSum_T (a : ℕ) (ha : 1 ≤ a) :
    HasSum (fun m : ℕ => (-1 : ℝ) ^ m / m ! * (((m : ℝ) + a) ^ 2)⁻¹) (T a) := by
  refine (summable_alt_mul fun m => ?_).hasSum
  have h1 : (1 : ℝ) ≤ (m : ℝ) + a := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rw [abs_inv, abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (by nlinarith)

/-- Discrete integration by parts: `∑ (-1)^m/m! · m g(m) = -∑ (-1)^m/m! · g(m+1)`. -/
lemma hasSum_shift (g : ℕ → ℝ) {A : ℝ}
    (h : HasSum (fun m : ℕ => (-1 : ℝ) ^ m / m ! * g (m + 1)) A) :
    HasSum (fun m : ℕ => (-1 : ℝ) ^ m / m ! * ((m : ℝ) * g m)) (-A) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, mul_zero,
    sub_zero]
  convert h.neg using 1
  funext m
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

/-- Recurrence `S (a+1) = a · S a - e⁻¹`. -/
theorem S_succ (a : ℕ) (ha : 1 ≤ a) : S (a + 1) = a * S a - exp (-1) := by
  have h1 : HasSum (fun m : ℕ => (-1 : ℝ) ^ m / m ! * (((m + 1 : ℕ) : ℝ) + a)⁻¹) (S (a + 1)) := by
    convert hasSum_S (a + 1) (by omega) using 2 with m
    push_cast; ring_nf
  have h2 := hasSum_shift (fun m : ℕ => ((m : ℝ) + a)⁻¹) h1
  have h3 : HasSum (fun m : ℕ => (-1 : ℝ) ^ m / m ! * ((m : ℝ) * ((m : ℝ) + a)⁻¹))
      (exp (-1) - a * S a) := by
    convert hasSum_exp_neg_one.sub ((hasSum_S a ha).mul_left (a : ℝ)) using 1
    funext m
    have : (m : ℝ) + a ≠ 0 := by
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha
      positivity
    field_simp
    ring
  have := h2.unique h3
  linarith

/-- Recurrence `T (a+1) = a · T a - S a`. -/
theorem T_succ (a : ℕ) (ha : 1 ≤ a) : T (a + 1) = a * T a - S a := by
  have h1 : HasSum (fun m : ℕ => (-1 : ℝ) ^ m / m ! * (((((m + 1 : ℕ) : ℝ) + a)) ^ 2)⁻¹)
      (T (a + 1)) := by
    convert hasSum_T (a + 1) (by omega) using 2 with m
    push_cast; ring_nf
  have h2 := hasSum_shift (fun m : ℕ => (((m : ℝ) + a) ^ 2)⁻¹) h1
  have h3 : HasSum (fun m : ℕ => (-1 : ℝ) ^ m / m ! * ((m : ℝ) * (((m : ℝ) + a) ^ 2)⁻¹))
      (S a - a * T a) := by
    convert (hasSum_S a ha).sub ((hasSum_T a ha).mul_left (a : ℝ)) using 1
    funext m
    have : (m : ℝ) + a ≠ 0 := by
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha
      positivity
    field_simp
    ring
  have := h2.unique h3
  linarith

theorem S_one : S 1 = 1 - exp (-1) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_exp_neg_one
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one] at h
  refine (hasSum_S 1 le_rfl).unique ?_
  convert h.neg using 1
  · funext m
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  · ring

/-- `T 1 = Ein(1)`. -/
theorem T_one : T 1 = einOne := by
  refine (hasSum_T 1 le_rfl).unique ?_
  convert hasSum_einOne using 1
  funext m
  rw [Nat.factorial_succ]
  push_cast
  field_simp

theorem S_closed (k : ℕ) : S (k + 1) = (k ! : ℝ) - tau k * exp (-1) := by
  induction k with
  | zero => simp [S_one, tau]
  | succ k ih =>
    rw [S_succ (k + 1) (by omega), ih, Nat.factorial_succ, tau]
    push_cast
    ring

theorem T_closed (k : ℕ) : T (k + 1) = (k ! : ℝ) * einOne + mu k + nu k * exp (-1) := by
  induction k with
  | zero => simp [T_one, mu, nu]
  | succ k ih =>
    rw [T_succ (k + 1) (by omega), ih, S_closed, Nat.factorial_succ, mu, nu]
    push_cast
    ring

/-! ### §4 The double series `W` and the forms `I n` -/

noncomputable def W (k j : ℕ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ) ^ m / m ! * (((m : ℝ) + k + 1) * ((m : ℝ) + j + 1))⁻¹

def p (n j : ℕ) : ℤ := (-1) ^ j * (n.choose j * (n + j).choose j)
def q (n k : ℕ) : ℤ := (-1) ^ k * (n.choose k * (2 * n + k).choose n)

noncomputable def I (n : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1), (q n k : ℝ) * p n j * W k j

/-- Partial fractions: `W k j = (S (k+1) - S (j+1)) / (j - k)` for `j ≠ k`, `W k k = T (k+1)`. -/
theorem W_ne (k j : ℕ) (h : k ≠ j) : W k j = (S (k + 1) - S (j + 1)) / ((j : ℝ) - k) := by
  have hjk : (j : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Ne.symm h))
  have := ((hasSum_S (k + 1) (by omega)).sub (hasSum_S (j + 1) (by omega))).div_const
    ((j : ℝ) - k)
  refine HasSum.tsum_eq ?_
  convert this using 1
  funext m
  push_cast
  have h1 : (m : ℝ) + (k + 1) ≠ 0 := by positivity
  have h2 : (m : ℝ) + (j + 1) ≠ 0 := by positivity
  field_simp
  ring

theorem W_diag (k : ℕ) : W k k = T (k + 1) := by
  refine HasSum.tsum_eq ?_
  convert hasSum_T (k + 1) (by omega) using 2 with m
  push_cast
  ring

/-- Coefficient of `Ein(1)` in `I n` (an integer). -/
def cE (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), q n k * p n k * (k ! : ℤ)

/-- Coefficient of `1` in `I n` (a rational with denominator dividing `lcm(1..n)`). -/
def c1 (n : ℕ) : ℚ :=
  ∑ k ∈ range (n + 1), (q n k * p n k * mu k : ℚ) +
    ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
      if j = k then 0 else (q n k * p n j : ℚ) * ((k ! : ℚ) - j !) / ((j : ℚ) - k)

/-- Coefficient of `e⁻¹` in `I n` (a rational with denominator dividing `lcm(1..n)`). -/
def ce (n : ℕ) : ℚ :=
  ∑ k ∈ range (n + 1), (q n k * p n k * nu k : ℚ) +
    ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
      if j = k then 0 else (q n k * p n j : ℚ) * ((tau j : ℚ) - tau k) / ((j : ℚ) - k)

lemma W_eq (j k : ℕ) : W k j = if j = k then (k ! : ℝ) * einOne + mu k + nu k * exp (-1)
    else (((k ! : ℝ) - j !) + ((tau j : ℝ) - tau k) * exp (-1)) / ((j : ℝ) - k) := by
  split_ifs with h
  · subst h; rw [W_diag, T_closed]
  · rw [W_ne k j (Ne.symm h), S_closed, S_closed]; ring

theorem I_eq_form (n : ℕ) : I n = (c1 n : ℝ) + (ce n : ℝ) * exp (-1) + (cE n : ℝ) * einOne := by
  set e := exp (-1) with he
  set E := einOne with hE
  -- diagonal and off-diagonal parts
  have hsplit : I n = (∑ j ∈ range (n + 1), (q n j : ℝ) * p n j * ((j ! : ℝ) * E + mu j + nu j * e))
      + ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1), (if j = k then 0 else (q n k : ℝ) * p n j *
          ((((k ! : ℝ) - j !) + ((tau j : ℝ) - tau k) * e) / ((j : ℝ) - k))) := by
    have hD : ∀ j ∈ range (n + 1), (q n j : ℝ) * p n j * ((j ! : ℝ) * E + mu j + nu j * e) =
        ∑ k ∈ range (n + 1), (if j = k then (q n k : ℝ) * p n k * ((k ! : ℝ) * E + mu k + nu k * e)
          else 0) := by
      intro j hj
      rw [Finset.sum_ite_eq]
      simp [hj]
    rw [Finset.sum_congr rfl hD, ← Finset.sum_add_distrib]
    unfold I
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [W_eq j k]
    split_ifs with h
    · subst h; ring
    · ring
  have e1 : (∑ j ∈ range (n + 1), (q n j : ℝ) * p n j * ((j ! : ℝ) * E + mu j + nu j * e)) =
      (∑ k ∈ range (n + 1), (q n k : ℝ) * p n k * mu k) +
        (∑ k ∈ range (n + 1), (q n k : ℝ) * p n k * nu k) * e +
        (∑ k ∈ range (n + 1), (q n k : ℝ) * p n k * (k ! : ℝ)) * E := by
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have e2 : (∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1), (if j = k then 0 else (q n k : ℝ) * p n j *
          ((((k ! : ℝ) - j !) + ((tau j : ℝ) - tau k) * e) / ((j : ℝ) - k)))) =
      (∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
        (if j = k then 0 else (q n k : ℝ) * p n j * ((k ! : ℝ) - j !) / ((j : ℝ) - k))) +
      (∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
        (if j = k then 0 else (q n k : ℝ) * p n j * ((tau j : ℝ) - tau k) / ((j : ℝ) - k))) * e := by
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · ring
    · ring
  have hc1 : (c1 n : ℝ) = (∑ k ∈ range (n + 1), (q n k : ℝ) * p n k * mu k) +
      ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
        (if j = k then 0 else (q n k : ℝ) * p n j * ((k ! : ℝ) - j !) / ((j : ℝ) - k)) := by
    unfold c1
    rw [Rat.cast_add, Rat.cast_sum, Rat.cast_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> push_cast <;> ring
  have hce : (ce n : ℝ) = (∑ k ∈ range (n + 1), (q n k : ℝ) * p n k * nu k) +
      ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
        (if j = k then 0 else (q n k : ℝ) * p n j * ((tau j : ℝ) - tau k) / ((j : ℝ) - k)) := by
    unfold ce
    rw [Rat.cast_add, Rat.cast_sum, Rat.cast_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> push_cast <;> ring
  have hcE : (cE n : ℝ) = ∑ k ∈ range (n + 1), (q n k : ℝ) * p n k * (k ! : ℝ) := by
    unfold cE
    push_cast; rfl
  rw [hsplit, e1, e2, hc1, hce, hcE]
  ring

/-- `(j - k) ∣ lcm(1..n)` for distinct `j, k ≤ n`. -/
lemma sub_dvd_lcmUpto {n j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) (h : j ≠ k) :
    ((j : ℤ) - k) ∣ (Nat.lcmUpto n : ℤ) := by
  rw [Int.dvd_natCast]
  unfold Nat.lcmUpto
  have hmem : ((j : ℤ) - k).natAbs ∈ Finset.Icc 1 n := by
    rw [Finset.mem_Icc]; omega
  exact Finset.dvd_lcm hmem

/-- Generic integrality: `lcm(1..n) · ∑_{j ≠ k} x_{jk}/(j-k) ∈ ℤ` for integers `x_{jk}`. -/
lemma lcm_mul_offdiag_isInt (n : ℕ) (x : ℕ → ℕ → ℤ) :
    ∃ z : ℤ, (Nat.lcmUpto n : ℚ) * (∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
      if j = k then 0 else (x j k : ℚ) / ((j : ℚ) - k)) = z := by
  refine ⟨∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
    if j = k then 0 else x j k * ((Nat.lcmUpto n : ℤ) / ((j : ℤ) - k)), ?_⟩
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  split_ifs with h
  · simp
  · have hjn : j ≤ n := by simp at hj; omega
    have hkn : k ≤ n := by simp at hk; omega
    have hd := sub_dvd_lcmUpto hjn hkn h
    have hne : ((j : ℚ) - k) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    rw [Int.cast_div hd (by push_cast; exact hne)]
    push_cast
    field_simp

theorem lcm_mul_c1_isInt (n : ℕ) : ∃ z : ℤ, (Nat.lcmUpto n : ℚ) * c1 n = z := by
  obtain ⟨z, hz⟩ := lcm_mul_offdiag_isInt n (fun j k => q n k * p n j * ((k ! : ℤ) - j !))
  refine ⟨Nat.lcmUpto n * ∑ k ∈ range (n + 1), q n k * p n k * mu k + z, ?_⟩
  unfold c1
  push_cast at hz ⊢
  linear_combination hz

theorem lcm_mul_ce_isInt (n : ℕ) : ∃ z : ℤ, (Nat.lcmUpto n : ℚ) * ce n = z := by
  obtain ⟨z, hz⟩ := lcm_mul_offdiag_isInt n (fun j k => q n k * p n j * (tau j - tau k))
  refine ⟨Nat.lcmUpto n * ∑ k ∈ range (n + 1), q n k * p n k * nu k + z, ?_⟩
  unfold ce
  push_cast at hz ⊢
  linear_combination hz

/-! ### §5 The hypergeometric identity (the hard step) -/

/-- `P̂(m) = ∑_j p n j / (m+j+1) = ∫₀¹ v^m P_n(v) dv`. -/
noncomputable def Phat (n m : ℕ) : ℝ := ∑ j ∈ range (n + 1), (p n j : ℝ) / ((m : ℝ) + j + 1)

/-- `Q̂(m) = ∑_k q n k / (m+k+1) = ∫₀¹ u^m Q_n(u) du`. -/
noncomputable def Qhat (n m : ℕ) : ℝ := ∑ k ∈ range (n + 1), (q n k : ℝ) / ((m : ℝ) + k + 1)

/-! ### §5a Finite hypergeometric identities -/

/-- `Dprod n x = (x+1)(x+2)⋯(x+n+1)`. -/
noncomputable def Dprod (n : ℕ) (x : ℝ) : ℝ := ∏ i ∈ range (n + 1), (x + i + 1)

lemma Dprod_pos (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < Dprod n x :=
  Finset.prod_pos fun i _ => by have := (Nat.cast_nonneg i : (0 : ℝ) ≤ i); linarith

/-- `Bsum n x = ∑_j (-1)^j C(n,j)/(x+j+1)`. -/
noncomputable def Bsum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * (n.choose j) / (x + j + 1)

lemma Bsum_succ (n : ℕ) (x : ℝ) : Bsum (n + 1) x = Bsum n x - Bsum n (x + 1) := by
  have e1 : Bsum (n + 1) x = (∑ j ∈ range (n + 1),
      (-1 : ℝ) ^ (j + 1) * ((n + 1).choose (j + 1)) / (x + j + 2)) + 1 / (x + 1) := by
    unfold Bsum
    rw [Finset.sum_range_succ' (fun j => (-1 : ℝ) ^ j * ((n + 1).choose j) / (x + j + 1))]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun j _ => by push_cast; ring
    · simp
  have e2 : (∑ j ∈ range (n + 1),
      (-1 : ℝ) ^ (j + 1) * ((n + 1).choose (j + 1)) / (x + j + 2)) =
      -Bsum n (x + 1) + ∑ j ∈ range (n + 1),
        (-1 : ℝ) ^ (j + 1) * (n.choose (j + 1)) / (x + j + 2) := by
    unfold Bsum
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.choose_succ_succ']; push_cast; ring
  have hz : (∑ j ∈ range (n + 1), (-1 : ℝ) ^ (j + 1) * (n.choose (j + 1)) / (x + j + 2)) =
      ∑ j ∈ range n, (-1 : ℝ) ^ (j + 1) * (n.choose (j + 1)) / (x + j + 2) := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self]
    simp
  have e3 : Bsum n x = (∑ j ∈ range n,
      (-1 : ℝ) ^ (j + 1) * (n.choose (j + 1)) / (x + j + 2)) + 1 / (x + 1) := by
    unfold Bsum
    rw [Finset.sum_range_succ' (fun j => (-1 : ℝ) ^ j * (n.choose j) / (x + j + 1))]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun j _ => by push_cast; ring
    · simp
  rw [e1, e2, hz, e3]
  ring

/-- `∑_j (-1)^j C(n,j)/(x+j+1) · (x+1)⋯(x+n+1) = n!`. -/
lemma Bsum_mul_Dprod (n : ℕ) : ∀ x : ℝ, 0 ≤ x → Bsum n x * Dprod n x = n ! := by
  induction n with
  | zero =>
    intro x hx
    have hx1 : x + 1 ≠ 0 := by linarith
    simp [Bsum, Dprod, hx1]
  | succ n ih =>
    intro x hx
    have h1 : Dprod (n + 1) x = Dprod n x * (x + n + 2) := by
      unfold Dprod
      rw [Finset.prod_range_succ]
      push_cast
      ring
    have h2 : Dprod (n + 1) x = (x + 1) * Dprod n (x + 1) := by
      unfold Dprod
      rw [Finset.prod_range_succ']
      have hp : (∏ i ∈ range (n + 1), (x + ((i + 1 : ℕ) : ℝ) + 1)) =
          ∏ i ∈ range (n + 1), (x + 1 + i + 1) :=
        Finset.prod_congr rfl fun i _ => by push_cast; ring
      rw [hp]
      simp only [Nat.cast_zero, add_zero]
      ring
    have ih1 := ih x hx
    have ih2 := ih (x + 1) (by linarith)
    rw [Bsum_succ, Nat.factorial_succ]
    push_cast
    linear_combination (Bsum n x) * h1 - (Bsum n (x + 1)) * h2 + (x + n + 2) * ih1 -
      (x + 1) * ih2

/-- The `n`-th finite difference kills polynomials of degree `< n`:
`∑_j (-1)^j C(n,j) (j+s+1)⋯(j+s+a) = 0` for `a < n`. -/
lemma alt_sum_poly_zero (n a s : ℕ) (ha : a < n) :
    ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * (n.choose j) * (∏ i ∈ range a, ((j : ℝ) + s + i + 1)) = 0 := by
  set P : Polynomial ℝ := ∏ i ∈ range a, (Polynomial.X + Polynomial.C ((s : ℝ) + i + 1)) with hP
  have hdeg : P.natDegree < n := by
    refine lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _) ?_
    have h1 : ∀ i ∈ range a, (Polynomial.X + Polynomial.C ((s : ℝ) + i + 1)).natDegree = 1 :=
      fun i _ => Polynomial.natDegree_X_add_C _
    rw [Finset.sum_congr rfl h1]
    simpa using ha
  have h0 := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) 0
  rw [fwdDiff_iter_eq_sum_shift] at h0
  have hterm : ∀ k ∈ range (n + 1), ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) • P.eval (0 + k • (1 : ℝ)) =
      (-1 : ℝ) ^ n * ((-1 : ℝ) ^ k * (n.choose k) * (∏ i ∈ range a, ((k : ℝ) + s + i + 1))) := by
    intro k hk
    have hk' : k ≤ n := by rw [Finset.mem_range] at hk; omega
    rw [zsmul_eq_mul, hP, Polynomial.eval_prod]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, nsmul_eq_mul, mul_one,
      zero_add]
    simp only [← add_assoc]
    push_cast
    have e1 : (-1 : ℝ) ^ n = (-1) ^ (n - k) * (-1) ^ k := by rw [← pow_add, Nat.sub_add_cancel hk']
    have e2 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    rw [e1]
    linear_combination (-((-1 : ℝ) ^ (n - k)) * (n.choose k : ℝ) *
      (∏ i ∈ range a, ((k : ℝ) + s + i + 1))) * e2
  have hsum : ∑ k ∈ range (n + 1), ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) •
      P.eval (0 + k • (1 : ℝ)) = (-1 : ℝ) ^ n * ∑ j ∈ range (n + 1),
        (-1 : ℝ) ^ j * (n.choose j) * (∏ i ∈ range a, ((j : ℝ) + s + i + 1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  have h3 : (-1 : ℝ) ^ n * ∑ j ∈ range (n + 1),
      (-1 : ℝ) ^ j * (n.choose j) * (∏ i ∈ range a, ((j : ℝ) + s + i + 1)) = 0 := by
    rw [← hsum]
    exact h0
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd h (pow_ne_zero _ (by norm_num))
  · exact h

/-- Generalised moment identity: for `a ≤ n`,
`(∑_j (-1)^j C(n,j) (j+s+1)⋯(j+s+a)/(x+j+1)) · (x+1)⋯(x+n+1) = n! ∏_{i<a} (s+i-x)`. -/
lemma key_sum (n s : ℕ) (x : ℝ) (hx : 0 ≤ x) : ∀ a, a ≤ n →
    (∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * (n.choose j) * (∏ i ∈ range a, ((j : ℝ) + s + i + 1)) /
      (x + j + 1)) * Dprod n x = n ! * ∏ i ∈ range a, ((s : ℝ) + i - x) := by
  intro a
  induction a with
  | zero =>
    intro _
    simpa [Bsum] using Bsum_mul_Dprod n x hx
  | succ a ih =>
    intro ha
    have hz := alt_sum_poly_zero n a s (by omega)
    have ih' := ih (by omega)
    have hsplit : (∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * (n.choose j) *
        (∏ i ∈ range (a + 1), ((j : ℝ) + s + i + 1)) / (x + j + 1)) =
        (∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * (n.choose j) * (∏ i ∈ range a, ((j : ℝ) + s + i + 1)))
        + ((s : ℝ) + a - x) * ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * (n.choose j) *
          (∏ i ∈ range a, ((j : ℝ) + s + i + 1)) / (x + j + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.prod_range_succ]
      have hj : (0 : ℝ) < x + j + 1 := by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
      field_simp
      try ring
    rw [hsplit, hz, zero_add, Finset.prod_range_succ]
    linear_combination ((s : ℝ) + a - x) * ih'

lemma factorial_mul_prod (b : ℕ) : ∀ c : ℕ,
    (b ! : ℝ) * ∏ i ∈ range c, ((b : ℝ) + i + 1) = (b + c) ! := by
  intro c
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, show b + (c + 1) = (b + c) + 1 by ring,
      Nat.factorial_succ (b + c)]
    push_cast
    ring

lemma choose_mul_factorial_eq_prod (n j : ℕ) :
    ((n + j).choose j : ℝ) * n ! = ∏ i ∈ range n, ((j : ℝ) + i + 1) := by
  have h1 : ((n + j).choose j) * j ! * n ! = (n + j) ! := by
    have := Nat.choose_mul_factorial_mul_factorial (show j ≤ n + j by omega)
    rwa [show n + j - j = n by omega] at this
  have h1' : ((n + j).choose j : ℝ) * j ! * n ! = (n + j) ! := by exact_mod_cast h1
  have h2 := factorial_mul_prod j n
  rw [show j + n = n + j by ring] at h2
  have hj : (0 : ℝ) < j ! := by positivity
  apply mul_left_cancel₀ hj.ne'
  linear_combination h1' - h2

lemma choose_two_mul_eq_prod (n k : ℕ) :
    ((2 * n + k).choose n : ℝ) * n ! = ∏ i ∈ range n, ((k : ℝ) + n + i + 1) := by
  have h1 : ((2 * n + k).choose n) * n ! * (n + k) ! = (2 * n + k) ! := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n + k by omega)
    rwa [show 2 * n + k - n = n + k by omega] at this
  have h1' : ((2 * n + k).choose n : ℝ) * n ! * (n + k) ! = (2 * n + k) ! := by exact_mod_cast h1
  have h2 := factorial_mul_prod (n + k) n
  rw [show n + k + n = 2 * n + k by ring] at h2
  have hp : (∏ i ∈ range n, (((n + k : ℕ) : ℝ) + i + 1)) = ∏ i ∈ range n, ((k : ℝ) + n + i + 1) :=
    Finset.prod_congr rfl fun i _ => by push_cast; ring
  rw [hp] at h2
  have hj : (0 : ℝ) < (n + k) ! := by positivity
  apply mul_left_cancel₀ hj.ne'
  linear_combination h1' - h2

lemma factorial_div_eq (n m : ℕ) : ((m ! : ℝ) / (m + n + 1) !) = 1 / Dprod n m := by
  have hfac := factorial_mul_prod m (n + 1)
  have hD := Dprod_pos n (Nat.cast_nonneg m)
  have hfac' : ((m + n + 1) ! : ℝ) = m ! * Dprod n m := by
    unfold Dprod
    rw [hfac, show m + (n + 1) = m + n + 1 by ring]
  rw [hfac']
  have hm : (m ! : ℝ) ≠ 0 := by positivity
  have hD' := hD.ne'
  field_simp

/-- Legendre orthogonality in partial-fraction form. -/
theorem Phat_eq (n m : ℕ) :
    Phat n m = (-1) ^ n * (∏ i ∈ range n, ((m : ℝ) - i)) * ((m ! : ℝ) / (m + n + 1) !) := by
  have hk := key_sum n 0 m (Nat.cast_nonneg m) n le_rfl
  simp only [Nat.cast_zero, add_zero, zero_add] at hk
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  have hD := Dprod_pos n (Nat.cast_nonneg m)
  have hP : Phat n m = (∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * (n.choose j) *
      (∏ i ∈ range n, ((j : ℝ) + i + 1)) / ((m : ℝ) + j + 1)) / n ! := by
    unfold Phat
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← choose_mul_factorial_eq_prod]
    unfold p
    push_cast
    field_simp
  have hPD : Phat n m * Dprod n m = ∏ i ∈ range n, ((i : ℝ) - m) := by
    rw [hP, div_mul_eq_mul_div, hk]
    field_simp
  have hP2 : Phat n m = (∏ i ∈ range n, ((i : ℝ) - m)) / Dprod n m := by
    rw [eq_div_iff hD.ne', hPD]
  have hneg : ∏ i ∈ range n, ((i : ℝ) - m) = (-1) ^ n * ∏ i ∈ range n, ((m : ℝ) - i) := by
    have : ∏ i ∈ range n, ((i : ℝ) - m) = ∏ i ∈ range n, ((-1) * ((m : ℝ) - i)) :=
      Finset.prod_congr rfl fun i _ => by ring
    rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hD' := hD.ne'
  rw [hP2, factorial_div_eq, hneg]
  field_simp

/-- The same moment identity for `Q_n`. -/
theorem Qhat_eq (n m : ℕ) :
    Qhat n m = (-1) ^ n * (∏ i ∈ range n, ((m : ℝ) - n - i)) * ((m ! : ℝ) / (m + n + 1) !) := by
  have hk := key_sum n n m (Nat.cast_nonneg m) n le_rfl
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  have hD := Dprod_pos n (Nat.cast_nonneg m)
  have hQ : Qhat n m = (∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * (n.choose j) *
      (∏ i ∈ range n, ((j : ℝ) + n + i + 1)) / ((m : ℝ) + j + 1)) / n ! := by
    unfold Qhat
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← choose_two_mul_eq_prod]
    unfold q
    push_cast
    field_simp
  have hQD : Qhat n m * Dprod n m = ∏ i ∈ range n, ((n : ℝ) + i - m) := by
    rw [hQ, div_mul_eq_mul_div, hk]
    field_simp
  have hQ2 : Qhat n m = (∏ i ∈ range n, ((n : ℝ) + i - m)) / Dprod n m := by
    rw [eq_div_iff hD.ne', hQD]
  have hneg : (∏ i ∈ range n, ((n : ℝ) + i - m)) = (-1) ^ n * ∏ i ∈ range n, ((m : ℝ) - n - i) := by
    have : ∏ i ∈ range n, ((n : ℝ) + i - m) = ∏ i ∈ range n, ((-1) * ((m : ℝ) - n - i)) :=
      Finset.prod_congr rfl fun i _ => by ring
    rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hD' := hD.ne'
  rw [hQ2, factorial_div_eq, hneg]
  field_simp

lemma hasSum_W (k j : ℕ) :
    HasSum (fun m : ℕ => (-1 : ℝ) ^ m / m ! * (((m : ℝ) + k + 1) * ((m : ℝ) + j + 1))⁻¹)
      (W k j) := by
  refine (summable_alt_mul fun m => ?_).hasSum
  have h1 : (1 : ℝ) ≤ (m : ℝ) + k + 1 := by
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h2 : (1 : ℝ) ≤ (m : ℝ) + j + 1 := by
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  rw [abs_inv, abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (by nlinarith)

/-- Step 1: `I n = ∑ₘ (-1)^m/m! · P̂(m) Q̂(m)`. -/
theorem hasSum_I_PQ (n : ℕ) :
    HasSum (fun m : ℕ => (-1 : ℝ) ^ m / m ! * (Phat n m * Qhat n m)) (I n) := by
  have h : HasSum (fun m : ℕ => ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
      (q n k : ℝ) * p n j * ((-1 : ℝ) ^ m / m ! * (((m : ℝ) + k + 1) * ((m : ℝ) + j + 1))⁻¹))
      (I n) := by
    unfold I
    exact hasSum_sum fun j _ => hasSum_sum fun k _ => (hasSum_W k j).mul_left _
  have hfun : (fun m : ℕ => (-1 : ℝ) ^ m / m ! * (Phat n m * Qhat n m)) =
      (fun m : ℕ => ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
      (q n k : ℝ) * p n j * ((-1 : ℝ) ^ m / m ! * (((m : ℝ) + k + 1) * ((m : ℝ) + j + 1))⁻¹)) := by
    funext m
    unfold Phat Qhat
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : (m : ℝ) + k + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + j + 1 ≠ 0 := by positivity
    field_simp
  rw [hfun]
  exact h

/-- Step 4: the shift identity `∑ (-1)^m/m! · m(m-1)⋯(m-K+1) h(m) = (-1)^K ∑ (-1)^m/m! · h(m+K)`. -/
theorem hasSum_prod_shift (K : ℕ) : ∀ (h : ℕ → ℝ) (A : ℝ),
    HasSum (fun m : ℕ => (-1 : ℝ) ^ m / m ! * h (m + K)) A →
    HasSum (fun m : ℕ => (-1 : ℝ) ^ m / m ! * ((∏ i ∈ range K, ((m : ℝ) - i)) * h m))
      ((-1) ^ K * A) := by
  induction K with
  | zero =>
    intro h A hA
    simpa using hA
  | succ K ih =>
    intro h A hA
    have hA' : HasSum (fun m : ℕ => (-1 : ℝ) ^ m / m ! * h (m + K + 1)) A := by
      simpa [add_assoc] using hA
    have h2 := ih (fun m => h (m + 1)) A hA'
    have h3 := hasSum_shift (fun m : ℕ => (∏ i ∈ range K, ((m : ℝ) - 1 - i)) * h m)
      (A := (-1) ^ K * A) ?_
    · convert h3 using 1
      · funext m
        rw [Finset.prod_range_succ']
        have hp : (∏ i ∈ range K, ((m : ℝ) - ((i + 1 : ℕ) : ℝ))) =
            ∏ i ∈ range K, ((m : ℝ) - 1 - i) :=
          Finset.prod_congr rfl fun i _ => by push_cast; ring
        rw [hp]
        push_cast
        ring
      · ring
    · convert h2 using 2 with m
      have hp : (∏ i ∈ range K, (((m + 1 : ℕ) : ℝ) - 1 - i)) = ∏ i ∈ range K, ((m : ℝ) - i) :=
        Finset.prod_congr rfl fun i _ => by push_cast; ring
      rw [hp]

/-- **Key identity** `I n = ∑ₘ (-1)^m/m! · ((m+2n)!/(m+3n+1)!)²`, proved here from the two finite
identities `Phat_eq`, `Qhat_eq` (steps 1, 3, 4 of the blueprint are formalized). -/
theorem I_eq_series (n : ℕ) :
    HasSum (fun m : ℕ => (-1 : ℝ) ^ m / m ! * (((m + 2 * n) ! : ℝ) / (m + 3 * n + 1) !) ^ 2)
      (I n) := by
  set h : ℕ → ℝ := fun m => ((m ! : ℝ) / (m + n + 1) !) ^ 2 with hh
  have hsum : Summable (fun m : ℕ => (-1 : ℝ) ^ m / m ! * (((m + 2 * n) ! : ℝ) / (m + 3 * n + 1) !) ^ 2) := by
    refine summable_alt_mul fun m => ?_
    have hle : ((m + 2 * n) ! : ℝ) ≤ (m + 3 * n + 1) ! := by
      exact_mod_cast Nat.factorial_le (by omega)
    have h0 : (0 : ℝ) ≤ ((m + 2 * n) ! : ℝ) / (m + 3 * n + 1) ! := by positivity
    have h1 : ((m + 2 * n) ! : ℝ) / (m + 3 * n + 1) ! ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hle
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ h0 h1
  obtain ⟨A, hA⟩ := hsum
  have hA' : HasSum (fun m : ℕ => (-1 : ℝ) ^ m / m ! * h (m + 2 * n)) A := by
    convert hA using 3 with m
    simp only [hh]
    rw [show m + 2 * n + n + 1 = m + 3 * n + 1 by ring]
  have hS := hasSum_prod_shift (2 * n) h A hA'
  have hsign : ((-1 : ℝ) ^ (2 * n)) = 1 := by rw [pow_mul]; simp
  rw [hsign, one_mul] at hS
  have hfun : (fun m : ℕ => (-1 : ℝ) ^ m / m ! * (Phat n m * Qhat n m)) =
      (fun m : ℕ => (-1 : ℝ) ^ m / m ! * ((∏ i ∈ range (2 * n), ((m : ℝ) - i)) * h m)) := by
    funext m
    rw [Phat_eq, Qhat_eq, two_mul, Finset.prod_range_add]
    have hp : (∏ i ∈ range n, ((m : ℝ) - ((n + i : ℕ) : ℝ))) = ∏ i ∈ range n, ((m : ℝ) - n - i) :=
      Finset.prod_congr rfl fun i _ => by push_cast; ring
    rw [hp]
    simp only [hh]
    have hs : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    linear_combination ((-1 : ℝ) ^ m / m ! * (∏ i ∈ range n, ((m : ℝ) - i)) *
      (∏ i ∈ range n, ((m : ℝ) - n - i)) * ((m ! : ℝ) / (m + n + 1) !) ^ 2) * hs
  have hPQ := hasSum_I_PQ n
  rw [hfun] at hPQ
  have := hPQ.unique hS
  rw [this]
  exact hA

/-! ### §6 Size and non-vanishing (alternating series) -/

/-- The positive terms `r n m = ((m+2n)!/(m+3n+1)!)² / m!` of the alternating series. -/
noncomputable def r (n m : ℕ) : ℝ := (((m + 2 * n) ! : ℝ) / (m + 3 * n + 1) !) ^ 2 / m !

lemma r_pos (n m : ℕ) : 0 < r n m := by unfold r; positivity

lemma r_succ (n m : ℕ) :
    r n (m + 1) = r n m * ((((m : ℝ) + 2 * n + 1) / ((m : ℝ) + 3 * n + 2)) ^ 2 / ((m : ℝ) + 1)) := by
  unfold r
  rw [show m + 1 + 2 * n = (m + 2 * n) + 1 by ring, show m + 1 + 3 * n + 1 = (m + 3 * n + 1) + 1 by
    ring, Nat.factorial_succ (m + 2 * n), Nat.factorial_succ (m + 3 * n + 1), Nat.factorial_succ m]
  push_cast
  field_simp
  ring

lemma r_factor_le (n m : ℕ) :
    (((m : ℝ) + 2 * n + 1) / ((m : ℝ) + 3 * n + 2)) ^ 2 / ((m : ℝ) + 1) ≤ 1 := by
  have h0 : (0 : ℝ) ≤ ((m : ℝ) + 2 * n + 1) / ((m : ℝ) + 3 * n + 2) := by positivity
  have h1 : ((m : ℝ) + 2 * n + 1) / ((m : ℝ) + 3 * n + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [div_le_one (by positivity)]
  have := pow_le_one₀ h0 h1 (n := 2)
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

lemma r_antitone (n : ℕ) : Antitone (r n) := by
  refine antitone_nat_of_succ_le fun m => ?_
  rw [r_succ]
  have := mul_le_mul_of_nonneg_left (r_factor_le n m) (r_pos n m).le
  rwa [mul_one] at this

lemma r_one_lt (n : ℕ) : r n 1 < r n 0 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, r_succ]
  have hlt : (((0 : ℕ) : ℝ) + 2 * n + 1) / (((0 : ℕ) : ℝ) + 3 * n + 2) < 1 := by
    rw [div_lt_one (by positivity)]; push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h0 : (0 : ℝ) ≤ (((0 : ℕ) : ℝ) + 2 * n + 1) / (((0 : ℕ) : ℝ) + 3 * n + 2) := by positivity
  have hsq : ((((0 : ℕ) : ℝ) + 2 * n + 1) / (((0 : ℕ) : ℝ) + 3 * n + 2)) ^ 2 < 1 := by
    nlinarith
  have hr := r_pos n 0
  simp only [Nat.cast_zero, zero_add, div_one] at hsq ⊢
  nlinarith

lemma hasSum_I_alt (n : ℕ) : HasSum (fun m : ℕ => (-1 : ℝ) ^ m * r n m) (I n) := by
  convert I_eq_series n using 2 with m
  unfold r
  ring

theorem I_pos (n : ℕ) : 0 < I n := by
  have h := (hasSum_I_alt n).tendsto_sum_nat
  have := (r_antitone n).alternating_series_le_tendsto h 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_one] at this
  norm_num at this
  linarith [r_one_lt n]

theorem I_le (n : ℕ) : I n ≤ (((2 * n) ! : ℝ) / (3 * n + 1) !) ^ 2 := by
  have h := (hasSum_I_alt n).tendsto_sum_nat
  have := (r_antitone n).tendsto_le_alternating_series h 0
  simp only [mul_zero, zero_add, Finset.sum_range_one, pow_zero, one_mul] at this
  unfold r at this
  simpa using this

/-! ### Coefficient bounds -/

lemma tau_bounds (k : ℕ) : 0 ≤ tau k ∧ tau k ≤ ((k + 1) ! : ℤ) := by
  induction k with
  | zero => simp [tau]
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih
    have hf : (1 : ℤ) ≤ ((k + 1) ! : ℤ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [tau, Nat.factorial_succ (k + 1)]
    push_cast
    have hk : (0 : ℤ) ≤ k := Nat.cast_nonneg k
    constructor
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℤ) ≤ (k : ℤ) + 1)]

lemma nu_bounds (k : ℕ) : 0 ≤ nu k ∧ nu k ≤ ((k : ℤ) + 1) * ((k + 1) ! : ℤ) := by
  induction k with
  | zero => simp [nu]
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih
    obtain ⟨t0, t1⟩ := tau_bounds k
    have hf : (1 : ℤ) ≤ ((k + 1) ! : ℤ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [nu, Nat.factorial_succ (k + 1)]
    push_cast
    have hk : (0 : ℤ) ≤ k := Nat.cast_nonneg k
    constructor
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℤ) ≤ (k : ℤ) + 1),
        mul_nonneg (by linarith : (0 : ℤ) ≤ 2 * k + 2) (by linarith : (0 : ℤ) ≤ ((k + 1) ! : ℤ))]

lemma p_nat_le (n j : ℕ) (hj : j ≤ n) : n.choose j * (n + j).choose j ≤ 8 ^ n :=
  calc n.choose j * (n + j).choose j ≤ 2 ^ n * 2 ^ (n + j) :=
        Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.choose_le_two_pow _ _)
    _ ≤ 2 ^ n * 2 ^ (2 * n) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ = 8 ^ n := by rw [← pow_add, show n + 2 * n = 3 * n by ring, pow_mul]; norm_num

lemma q_nat_le (n k : ℕ) (hk : k ≤ n) : n.choose k * (2 * n + k).choose n ≤ 16 ^ n :=
  calc n.choose k * (2 * n + k).choose n ≤ 2 ^ n * 2 ^ (2 * n + k) :=
        Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.choose_le_two_pow _ _)
    _ ≤ 2 ^ n * 2 ^ (3 * n) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ = 16 ^ n := by rw [← pow_add, show n + 3 * n = 4 * n by ring, pow_mul]; norm_num

lemma abs_p_le (n j : ℕ) (hj : j ≤ n) : |(p n j : ℚ)| ≤ 8 ^ n := by
  unfold p
  push_cast
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
  exact_mod_cast p_nat_le n j hj

lemma abs_q_le (n k : ℕ) (hk : k ≤ n) : |(q n k : ℚ)| ≤ 16 ^ n := by
  unfold q
  push_cast
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
  exact_mod_cast q_nat_le n k hk

lemma succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

/-- Crude coefficient bound: `|ce n| + |cE n| ≤ 1024^{n+1} (n+1)!`. -/
theorem coeff_bound_rat (n : ℕ) :
    |ce n| + |(cE n : ℚ)| ≤ 1024 ^ (n + 1) * (n + 1) ! := by
  set F : ℚ := ((n + 1) ! : ℚ) with hF
  have hF0 : 0 ≤ F := by positivity
  set M : ℚ := 16 ^ n * 8 ^ n * (((n : ℚ) + 1) * F) with hM
  have hM0 : 0 ≤ M := by positivity
  have hmem : ∀ k ∈ range (n + 1), k ≤ n := fun k hk => by rw [Finset.mem_range] at hk; omega
  have hfac : ∀ k ∈ range (n + 1), ((k + 1) ! : ℚ) ≤ F := fun k hk => by
    rw [hF]; exact_mod_cast Nat.factorial_le (by have := hmem k hk; omega)
  -- term bounds
  have hT1 : ∀ k ∈ range (n + 1), |(q n k * p n k * nu k : ℚ)| ≤ M := by
    intro k hk
    obtain ⟨n0, n1⟩ := nu_bounds k
    have hnu : |(nu k : ℚ)| ≤ ((n : ℚ) + 1) * F := by
      rw [abs_of_nonneg (by exact_mod_cast n0)]
      have : (nu k : ℚ) ≤ ((k : ℚ) + 1) * ((k + 1) ! : ℚ) := by exact_mod_cast n1
      have hk1 : (k : ℚ) + 1 ≤ (n : ℚ) + 1 := by have := hmem k hk; exact_mod_cast (by omega : k + 1 ≤ n + 1)
      calc (nu k : ℚ) ≤ ((k : ℚ) + 1) * ((k + 1) ! : ℚ) := this
        _ ≤ ((n : ℚ) + 1) * F := mul_le_mul hk1 (hfac k hk) (by positivity) (by positivity)
    rw [abs_mul, abs_mul]
    have hq := abs_q_le n k (hmem k hk)
    have hp := abs_p_le n k (hmem k hk)
    rw [hM]
    gcongr
  have hT2 : ∀ j ∈ range (n + 1), ∀ k ∈ range (n + 1),
      |(if j = k then 0 else (q n k * p n j : ℚ) * ((tau j : ℚ) - tau k) / ((j : ℚ) - k))| ≤ M := by
    intro j hj k hk
    split_ifs with h
    · rw [abs_zero]; exact hM0
    · have hjk : (1 : ℚ) ≤ |(j : ℚ) - k| := by
        have hz : ((j : ℤ) - k) ≠ 0 := by omega
        have := Int.one_le_abs hz
        exact_mod_cast this
      rw [abs_div]
      refine (div_le_self (abs_nonneg _) hjk).trans ?_
      obtain ⟨tj0, tj1⟩ := tau_bounds j
      obtain ⟨tk0, tk1⟩ := tau_bounds k
      have tj1' : (tau j : ℚ) ≤ F := (by exact_mod_cast tj1 : (tau j : ℚ) ≤ ((j + 1) ! : ℚ)).trans (hfac j hj)
      have tk1' : (tau k : ℚ) ≤ F := (by exact_mod_cast tk1 : (tau k : ℚ) ≤ ((k + 1) ! : ℚ)).trans (hfac k hk)
      have tj0' : (0 : ℚ) ≤ tau j := by exact_mod_cast tj0
      have tk0' : (0 : ℚ) ≤ tau k := by exact_mod_cast tk0
      have ht : |(tau j : ℚ) - tau k| ≤ F := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hq := abs_q_le n k (hmem k hk)
      have hp := abs_p_le n j (hmem j hj)
      rw [abs_mul, abs_mul]
      calc |(q n k : ℚ)| * |(p n j : ℚ)| * |(tau j : ℚ) - tau k| ≤ 16 ^ n * 8 ^ n * F := by gcongr
        _ ≤ M := by
          rw [hM]
          have : F ≤ ((n : ℚ) + 1) * F := le_mul_of_one_le_left hF0 (by
            have := (Nat.cast_nonneg n : (0 : ℚ) ≤ n); linarith)
          gcongr
  have hT3 : ∀ k ∈ range (n + 1), |((q n k : ℚ) * p n k * (k ! : ℚ))| ≤ M := by
    intro k hk
    have hq := abs_q_le n k (hmem k hk)
    have hp := abs_p_le n k (hmem k hk)
    have hkf : |((k ! : ℚ))| ≤ ((n : ℚ) + 1) * F := by
      rw [abs_of_nonneg (by positivity)]
      have h1 : ((k ! : ℚ)) ≤ F := (by exact_mod_cast Nat.factorial_le (by omega) :
        ((k ! : ℚ)) ≤ ((k + 1) ! : ℚ)).trans (hfac k hk)
      have := (Nat.cast_nonneg n : (0 : ℚ) ≤ n)
      nlinarith
    rw [abs_mul, abs_mul, hM]
    gcongr
  -- sums
  have hce : |ce n| ≤ ((n : ℚ) + 1) * M + ((n : ℚ) + 1) * (((n : ℚ) + 1) * M) := by
    unfold ce
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum hT1).trans ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      norm_num
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun j hj => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k hk => hT2 j hj k hk)).trans ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      norm_num
  have hcE : |(cE n : ℚ)| ≤ ((n : ℚ) + 1) * M := by
    unfold cE
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hT3).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  -- final arithmetic
  have hx1 : (1 : ℚ) ≤ (n : ℚ) + 1 := by have := (Nat.cast_nonneg n : (0 : ℚ) ≤ n); linarith
  have h2n : (n : ℚ) + 1 ≤ 2 ^ n := by exact_mod_cast succ_le_two_pow n
  have hcube : ((n : ℚ) + 1) ^ 3 ≤ 8 ^ n := by
    calc ((n : ℚ) + 1) ^ 3 ≤ (2 ^ n) ^ 3 := pow_le_pow_left₀ (by linarith) h2n 3
      _ = 8 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hA : 0 ≤ (16 : ℚ) ^ n * 8 ^ n * F := by positivity
  have hpow : (1024 : ℚ) ^ (n + 1) = 1024 * (16 ^ n * 8 ^ n * 8 ^ n) := by
    rw [pow_succ, show (1024 : ℚ) = 16 * 8 * 8 by norm_num, mul_pow, mul_pow]; ring
  have hsq : ((n : ℚ) + 1) ^ 2 ≤ ((n : ℚ) + 1) ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg ((n : ℚ) + 1)) (by linarith : (0 : ℚ) ≤ (n : ℚ) + 1 - 1)]
  calc |ce n| + |(cE n : ℚ)| ≤ ((n : ℚ) + 1) * M + ((n : ℚ) + 1) * (((n : ℚ) + 1) * M) +
        ((n : ℚ) + 1) * M := by linarith
    _ = (2 * ((n : ℚ) + 1) ^ 2 + ((n : ℚ) + 1) ^ 3) * (16 ^ n * 8 ^ n * F) := by rw [hM]; ring
    _ ≤ (3 * 8 ^ n) * (16 ^ n * 8 ^ n * F) := by
        apply mul_le_mul_of_nonneg_right _ hA
        nlinarith
    _ ≤ 1024 ^ (n + 1) * F := by
        rw [hpow]
        have h8 : (0 : ℚ) ≤ 8 ^ n := by positivity
        nlinarith [mul_nonneg h8 hA]

/-- Crude coefficient bound: `|ce n| + |cE n| ≤ 1024^{n+1} (n+1)!`. -/
theorem coeff_bound (n : ℕ) :
    |(ce n : ℝ)| + |(cE n : ℝ)| ≤ 1024 ^ (n + 1) * (n + 1) ! := by
  have h := coeff_bound_rat n
  have h' : ((|ce n| + |(cE n : ℚ)| : ℚ) : ℝ) ≤ ((1024 ^ (n + 1) * (n + 1) ! : ℚ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  exact h'

/-! ### §7 Assembly -/

/-- `lcm(1..n) ≤ K^n` with `K = e^{log 4 + 4}` (Chebyshev's bound `ψ(x) ≤ (log 4 + 4) x`). -/
lemma lcmUpto_le (n : ℕ) : (Nat.lcmUpto n : ℝ) ≤ exp (Real.log 4 + 4) ^ n := by
  have h1 := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  rw [Chebyshev.psi_eq_log_lcmUpto] at h1
  have hpos : (0 : ℝ) < Nat.lcmUpto n := by exact_mod_cast Nat.lcmUpto_pos n
  rw [← exp_mul_natCast, ← exp_log hpos]
  exact exp_le_exp.mpr h1

/-- `(2n)!/(3n+1)! ≤ 1/(n+1)!`, from `(2n)! (n+1)! ∣ (3n+1)!`. -/
lemma factorial_ratio_le (n : ℕ) : ((2 * n) ! : ℝ) / (3 * n + 1) ! ≤ 1 / (n + 1) ! := by
  have hd := Nat.factorial_mul_factorial_dvd_factorial_add (2 * n) (n + 1)
  rw [show 2 * n + (n + 1) = 3 * n + 1 by ring] at hd
  have hle : ((2 * n) ! * (n + 1) ! : ℝ) ≤ (3 * n + 1) ! := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) hd
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma factorial_bound1 (n : ℕ) : ((n + 1 + 1) ! : ℝ) / ((n + 1) ! : ℝ) ^ 2 ≤ 2 / n ! := by
  rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ n + 1) hn) (sq_nonneg (n ! : ℝ))]

lemma factorial_bound2 (n : ℕ) : ((n + 1) ! : ℝ) / ((n + 1 + 1) ! : ℝ) ^ 2 ≤ 1 / n ! := by
  have h1 : ((n + 1) ! : ℝ) ≤ (n + 1 + 1) ! := by exact_mod_cast Nat.factorial_le (by omega)
  have h2 : ((n) ! : ℝ) ≤ (n + 1 + 1) ! := by exact_mod_cast Nat.factorial_le (by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, sq]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

lemma factorial_bound3 (n : ℕ) : (1 / ((n + 1) ! : ℝ)) ^ 2 ≤ 1 / n ! := by
  have h1 : ((n) ! : ℝ) ≤ (n + 1) ! := by exact_mod_cast Nat.factorial_le (by omega)
  have h2 : (1 : ℝ) ≤ (n + 1) ! := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul, sq]
  nlinarith

lemma tendsto_geom_div_factorial (C x : ℝ) :
    Tendsto (fun n : ℕ => C * x ^ n / n !) atTop (𝓝 0) := by
  have := (FloorSemiring.tendsto_pow_div_factorial_atTop x).const_mul C
  simpa [mul_div_assoc] using this

theorem goodLinearForms : GoodLinearForms := by
  have hK0 : 0 < exp (Real.log 4 + 4) := exp_pos _
  choose a ha using lcm_mul_c1_isInt
  choose b hb using lcm_mul_ce_isInt
  have hd0 : ∀ n, (0 : ℝ) < Nat.lcmUpto n := fun n => by exact_mod_cast Nat.lcmUpto_pos n
  have ha' : ∀ n, (a n : ℝ) = (Nat.lcmUpto n : ℝ) * (c1 n : ℝ) := by
    intro n
    have := congrArg (fun x : ℚ => (x : ℝ)) (ha n)
    push_cast at this
    linarith
  have hb' : ∀ n, (b n : ℝ) = (Nat.lcmUpto n : ℝ) * (ce n : ℝ) := by
    intro n
    have := congrArg (fun x : ℚ => (x : ℝ)) (hb n)
    push_cast at this
    linarith
  set K := exp (Real.log 4 + 4) with hK
  -- coefficient bound `U n` and form bound `V n`
  have hU : ∀ n, |((b n : ℤ) : ℝ)| + |(((Nat.lcmUpto n : ℤ) * cE n : ℤ) : ℝ)| ≤
      K ^ n * (1024 ^ (n + 1) * (n + 1) !) := by
    intro n
    rw [hb' n]
    push_cast
    rw [abs_mul, abs_mul, abs_of_pos (hd0 n), ← mul_add]
    exact mul_le_mul (lcmUpto_le n) (coeff_bound n) (by positivity) (by positivity)
  have hV : ∀ n, |(Nat.lcmUpto n : ℝ) * I n| ≤ K ^ n * (1 / n !) := by
    intro n
    rw [abs_of_pos (mul_pos (hd0 n) (I_pos n))]
    have h1 : I n ≤ 1 / n ! := by
      refine (I_le n).trans ?_
      refine (pow_le_pow_left₀ (by positivity) (factorial_ratio_le n) 2).trans ?_
      exact factorial_bound3 n
    exact mul_le_mul (lcmUpto_le n) h1 (I_pos n).le (by positivity)
  have hV2 : ∀ n, |(Nat.lcmUpto n : ℝ) * I n| ≤ K ^ n * (1 / ((n + 1) ! : ℝ)) ^ 2 := by
    intro n
    rw [abs_of_pos (mul_pos (hd0 n) (I_pos n))]
    have h1 : I n ≤ (1 / ((n + 1) ! : ℝ)) ^ 2 :=
      (I_le n).trans (pow_le_pow_left₀ (by positivity) (factorial_ratio_le n) 2)
    exact mul_le_mul (lcmUpto_le n) h1 (I_pos n).le (by positivity)
  refine ⟨a, b, fun n => (Nat.lcmUpto n : ℤ) * cE n, fun n => (Nat.lcmUpto n : ℝ) * I n,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    beta_reduce
    rw [ha' n, hb' n, I_eq_form]
    push_cast
    ring
  · intro n
    exact (mul_pos (hd0 n) (I_pos n)).ne'
  · refine squeeze_zero_norm (fun n => hV n) ?_
    exact (tendsto_geom_div_factorial 1 K).congr fun n => by ring
  · refine squeeze_zero (fun n => by positivity) (fun n => ?_)
      (tendsto_geom_div_factorial (2 * K * 1024 ^ 2) (K ^ 2 * 1024))
    have hA := hU (n + 1)
    have hB := hV2 n
    calc _ ≤ (K ^ (n + 1) * (1024 ^ (n + 1 + 1) * ((n + 1 + 1) ! : ℝ))) *
          (K ^ n * (1 / ((n + 1) ! : ℝ)) ^ 2) :=
          mul_le_mul hA hB (abs_nonneg _) (by positivity)
      _ = 1024 ^ 2 * K * (K ^ 2 * 1024) ^ n * (((n + 1 + 1) ! : ℝ) / ((n + 1) ! : ℝ) ^ 2) := by
          ring
      _ ≤ 1024 ^ 2 * K * (K ^ 2 * 1024) ^ n * (2 / n !) :=
          mul_le_mul_of_nonneg_left (factorial_bound1 n) (by positivity)
      _ = 2 * K * 1024 ^ 2 * (K ^ 2 * 1024) ^ n / n ! := by ring
  · refine squeeze_zero (fun n => by positivity) (fun n => ?_)
      (tendsto_geom_div_factorial (1024 * K) (K ^ 2 * 1024))
    have hA := hU n
    have hB := hV2 (n + 1)
    calc _ ≤ (K ^ n * (1024 ^ (n + 1) * ((n + 1) ! : ℝ))) *
          (K ^ (n + 1) * (1 / ((n + 1 + 1) ! : ℝ)) ^ 2) :=
          mul_le_mul hA hB (abs_nonneg _) (by positivity)
      _ = 1024 * K * (K ^ 2 * 1024) ^ n * (((n + 1) ! : ℝ) / ((n + 1 + 1) ! : ℝ) ^ 2) := by
          ring
      _ ≤ 1024 * K * (K ^ 2 * 1024) ^ n * (1 / n !) :=
          mul_le_mul_of_nonneg_left (factorial_bound2 n) (by positivity)
      _ = 1024 * K * (K ^ 2 * 1024) ^ n / n ! := by ring

/-- **Aptekarev's theorem**: `γ` or `δ` is irrational. -/
theorem aptekarev : AptekarevStatement := aptekarevStatement_of_linearForms goodLinearForms

end EulerMascheroni.Rivoal

/-- **Aptekarev (2009) / Rivoal (2012).** At least one of the Euler–Mascheroni constant `γ` and
the Euler–Gompertz constant `δ` is irrational. -/
theorem EulerMascheroni.aptekarevStatement_holds : EulerMascheroni.AptekarevStatement :=
  EulerMascheroni.Rivoal.aptekarev
