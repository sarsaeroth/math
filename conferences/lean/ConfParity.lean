import Mathlib
import ConfWeighing

/-!
# Conference matrices: the parity of `½ xᵀ C x` and the `d = 4k² + 1` non-attainment

Notes: `work/lean_conf/notes.md`; paper §9 (`sections/conference.tex`),
`work/wang_adapt/notes.md` Prop. 1.4.

* `sum_sum_split`   : `Σ_{i,j} f i j = Σ_i f i i + Σ_{i<j} (f i j + f j i)` (any additive monoid).
* `form_eq_two_halfForm` : `xᵀ C x = 2 Q` with `Q = Σ_{i<j} C_ij x_i x_j` (zero diagonal, symmetric).
* `halfForm_modEq`  : `Q ≡ C(n,2) (mod 2)` for a symmetric zero-diagonal `±1` matrix and `x ∈ {±1}ⁿ`.
* `halfForm_odd`    : `n ≡ 2 (mod 4)` ⇒ `Q` is odd (so `M` is odd for every conference matrix).
* `conf_form_bound` : Momihara–Suda for conference matrices: `2(a+1)·xᵀCx ≤ n d + n a (a+2)`, `a` odd.
* `halfForm_le_of_four_sq_add_one` : for `d = 4k² + 1`, `n = d + 1`, `k ≥ 1`:  `Q ≤ n k − 1`,
  i.e. the integrality bound `n k` is never attained (paper Prop. symeq, "In particular").
* `square_order_deficit` : at square order `d = r²` (`r` odd, `n = r² + 1`), with `δ = n r/2 − Q(x)`:
  `Σ_v (s_v − r)² = 4 r δ` (so `‖P₋x‖² = δ / r`) and `δ` is even (wang_adapt Prop. 3.1 (i)–(ii);
  the conference analogue of Wang (5.1)).
-/

open Matrix Finset

namespace Quadratic.Conference

/-- Splitting a double sum over `Fin n` into diagonal and strict upper triangle. -/
theorem sum_sum_split {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → M) :
    ∑ i, ∑ j, f i j = ∑ i, f i i + ∑ i, ∑ j, if i < j then f i j + f j i else 0 := by
  have hsplit : ∀ i j, f i j = (if i = j then f i j else 0) + (if i < j then f i j else 0) +
      (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  have hdiag : ∑ i, ∑ j, (if i = j then f i j else 0) = ∑ i, f i i := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_ite_eq]; simp
  have hlow : ∑ i, ∑ j, (if j < i then f i j else 0) = ∑ i, ∑ j, (if i < j then f j i else 0) := by
    rw [sum_comm]
  have hup : ∑ i, ∑ j, (if i < j then f i j + f j i else 0) =
      ∑ i, ∑ j, (if i < j then f i j else 0) + ∑ i, ∑ j, (if i < j then f j i else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  calc ∑ i, ∑ j, f i j = ∑ i, ∑ j, ((if i = j then f i j else 0) + (if i < j then f i j else 0) +
        (if j < i then f i j else 0)) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => hsplit i j
    _ = _ := by
        simp only [sum_add_distrib]
        rw [hdiag, hlow, hup, add_assoc]

/-- For a symmetric function with zero diagonal, the double sum is twice the upper triangle. -/
theorem sum_sum_symm {n : ℕ} (f : Fin n → Fin n → ℤ) (hs : ∀ i j, f i j = f j i)
    (hd : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = 2 * ∑ i, ∑ j, if i < j then f i j else 0 := by
  rw [sum_sum_split, mul_sum]
  simp only [hd, sum_const_zero, zero_add, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [hs j i]; ring
  · simp

variable {n : ℕ}

/-- `Q(x) = Σ_{i<j} C_ij x_i x_j`, so that `M = max_x Q(x)`. -/
def halfForm (C : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) : ℤ :=
  ∑ i, ∑ j, if i < j then C i j * x i * x j else 0

theorem form_eq_two_halfForm (C : Matrix (Fin n) (Fin n) ℤ) (hS : Cᵀ = C) (hdiag : ∀ i, C i i = 0)
    (x : Fin n → ℤ) : x ⬝ᵥ (C *ᵥ x) = 2 * halfForm C x := by
  have e : x ⬝ᵥ (C *ᵥ x) = ∑ i, ∑ j, C i j * x i * x j := by
    simp only [dotProduct, mulVec, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e, halfForm]
  apply sum_sum_symm
  · intro i j; rw [symm_apply hS i j]; ring
  · intro i; rw [hdiag]; ring

theorem choose_two_mul (n : ℕ) : (n.choose 2 : ℤ) * 2 = n * (n - 1) := by
  rcases n with _ | k
  · simp
  · have h := Nat.add_one_mul_choose_eq k 1
    rw [Nat.choose_one_right] at h
    have h' : ((k + 1 : ℕ) : ℤ) * k = ((k + 1).choose 2 : ℕ) * 2 := by exact_mod_cast h
    push_cast at h' ⊢
    linarith

/-- The number of pairs `i < j` in `Fin n` is `C(n,2)`. -/
theorem sum_lt_pairs (n : ℕ) :
    ∑ i : Fin n, ∑ j : Fin n, (if i < j then (1 : ℤ) else 0) = n.choose 2 := by
  have h := sum_sum_symm (fun i j : Fin n => if i = j then (0 : ℤ) else 1)
    (fun i j => by by_cases h : i = j <;> simp [h, eq_comm]) (fun i => by simp)
  have hrow : ∀ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℤ) else 1) = n - 1 := fun i => by
    have e : ∀ j : Fin n, (if i = j then (0 : ℤ) else 1) = 1 - if i = j then 1 else 0 :=
      fun j => by split_ifs <;> simp
    simp only [e, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      sum_ite_eq, mem_univ, if_true]
  simp only [hrow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have h2 : ∀ i j : Fin n, (if i < j then (if i = j then (0 : ℤ) else 1) else 0) =
      if i < j then 1 else 0 := fun i j => by
    split_ifs with h1 h2 <;> first | rfl | exact absurd h2 h1.ne
  simp only [h2] at h
  have := choose_two_mul n
  linarith

variable (C : Matrix (Fin n) (Fin n) ℤ)

/-- **Parity** (wang_adapt Prop. 1.4): for a symmetric zero-diagonal `±1` matrix and `x ∈ {±1}ⁿ`,
`Q(x) = Σ_{i<j} C_ij x_i x_j ≡ C(n,2) (mod 2)`. -/
theorem halfForm_modEq (hoff : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) (x : Fin n → ℤ)
    (hx : ∀ v, x v = 1 ∨ x v = -1) : halfForm C x ≡ n.choose 2 [ZMOD 2] := by
  rw [Int.modEq_iff_dvd, ← sum_lt_pairs, halfForm]
  simp only [← sum_sub_distrib]
  refine dvd_sum fun i _ => dvd_sum fun j _ => ?_
  split_ifs with h
  · rcases hoff i j h.ne with h2 | h2 <;> rcases hx i with h1 | h1 <;> rcases hx j with h3 | h3 <;>
      rw [h1, h2, h3] <;> norm_num
  · simp

theorem odd_choose_two_of_mod_four (hn : n % 4 = 2) : Odd (n.choose 2 : ℤ) := by
  have h := choose_two_mul n
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 2 := ⟨n / 4, by omega⟩
  push_cast at h
  exact ⟨4 * m ^ 2 + 3 * m, by nlinarith⟩

/-- `n ≡ 2 (mod 4)` ⇒ `Q(x)` is odd for every sign vector: `M` is odd for every conference matrix. -/
theorem halfForm_odd (hoff : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) (x : Fin n → ℤ)
    (hx : ∀ v, x v = 1 ∨ x v = -1) (hn : n % 4 = 2) : Odd (halfForm C x) := by
  have h1 := halfForm_modEq C hoff x hx
  have h2 := odd_choose_two_of_mod_four hn
  rw [Int.odd_iff] at h2 ⊢
  rw [Int.ModEq] at h1
  omega

lemma isTernary_of_conf (hdiag : ∀ i, C i i = 0) (hoff : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) :
    IsTernary C := fun i j => by
  by_cases h : i = j
  · subst h; exact Or.inl (hdiag i)
  · exact Or.inr (hoff i j h)

/-- Momihara–Suda bound for a conference matrix (Prop. MS): with `a` odd and `d` odd,
`2(a+1) · xᵀ C x ≤ n d + n a (a + 2)`. -/
theorem conf_form_bound (hS : Cᵀ = C) (hdiag : ∀ i, C i i = 0)
    (hoff : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) (d : ℤ) (hC : C * C = d • 1) (hd : Odd d)
    (a : ℤ) (ha : Odd a) (x : Fin n → ℤ) (hx : ∀ v, x v = 1 ∨ x v = -1) :
    2 * (a + 1) * (x ⬝ᵥ (C *ᵥ x)) ≤ n * d + n * (a * (a + 2)) := by
  have hr : Odd (d - (a + 1)) := by
    obtain ⟨p, hp⟩ := hd; obtain ⟨q, hq⟩ := ha; exact ⟨p - q - 1, by linarith⟩
  have := form_bound C (isTernary_of_conf C hdiag hoff) hS d hC x hx (a + 1) hr
  simp only [Fintype.card_fin] at this
  nlinarith

/-- **Non-attainment at `d = 4k² + 1`** (paper Prop. symeq, last claim; wang_adapt Prop. 1.4):
for a symmetric conference matrix of order `n = 4k² + 2` with `C² = (4k²+1) I` and `k ≥ 1`,
every `x ∈ {±1}ⁿ` has `Q(x) ≤ n k − 1`, while the Momihara–Suda bound is `n k`. -/
theorem halfForm_le_of_four_sq_add_one (hS : Cᵀ = C) (hdiag : ∀ i, C i i = 0)
    (hoff : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) (k : ℤ) (hk : 1 ≤ k)
    (hC : C * C = (4 * k ^ 2 + 1) • 1) (hn : (n : ℤ) = 4 * k ^ 2 + 2) (x : Fin n → ℤ)
    (hx : ∀ v, x v = 1 ∨ x v = -1) : halfForm C x ≤ n * k - 1 := by
  have hr : Odd ((4 * k ^ 2 + 1) - 2 * k) := ⟨2 * k ^ 2 - k, by ring⟩
  have hb := form_bound C (isTernary_of_conf C hdiag hoff) hS _ hC x hx (2 * k) hr
  rw [form_eq_two_halfForm C hS hdiag x] at hb
  simp only [Fintype.card_fin] at hb
  rw [hn] at hb
  -- `8 k Q ≤ 8 k² n`
  have hQ : halfForm C x ≤ n * k := by
    rw [hn]
    have hk0 : (0 : ℤ) < k := by linarith
    nlinarith
  have hn4 : n % 4 = 2 := by
    have h' : (n : ℤ) = 4 * k ^ 2 + 2 := hn
    generalize k ^ 2 = K at h'
    omega
  have hodd := halfForm_odd C hoff x hx hn4
  have heven : Even ((n : ℤ) * k) := by
    apply Even.mul_right; rw [hn]; exact ⟨2 * k ^ 2 + 1, by ring⟩
  rw [Int.odd_iff] at hodd
  rw [Int.even_iff] at heven
  generalize (n : ℤ) * k = P at *
  omega

/-- **Square orders** (wang_adapt Prop. 3.1 (i)–(ii)): for `C² = r² I`, `r` odd, `n = r² + 1`,
the integer `δ = n r / 2 − Q(x)` satisfies `Σ_v (s_v − r)² = 4 r δ` and is even.  Hence
`D = ‖P₋x‖² = δ / r ∈ (2/r) ℤ`. -/
theorem square_order_deficit (hS : Cᵀ = C) (hdiag : ∀ i, C i i = 0)
    (hoff : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) (r : ℤ) (hr : Odd r)
    (hC : C * C = (r ^ 2) • 1) (hn : (n : ℤ) = r ^ 2 + 1) (x : Fin n → ℤ)
    (hx : ∀ v, x v = 1 ∨ x v = -1) :
    ∃ δ : ℤ, 2 * δ = n * r - 2 * halfForm C x ∧ Even δ ∧
      ∑ v, (field C x v - r) ^ 2 = 4 * r * δ := by
  obtain ⟨t, rfl⟩ := hr
  have hn4 : n % 4 = 2 := by
    have h' : (n : ℤ) = 4 * (t ^ 2 + t) + 2 := by rw [hn]; ring
    generalize t ^ 2 + t = K at h'
    omega
  have hQ := halfForm_odd C hoff x hx hn4
  obtain ⟨q, hq⟩ := hQ
  refine ⟨(2 * t ^ 2 + 2 * t + 1) * (2 * t + 1) - halfForm C x, ?_, ?_, ?_⟩
  · rw [hn]; ring
  · refine ⟨2 * t ^ 3 + 3 * t ^ 2 + 2 * t - q, ?_⟩
    rw [hq]; ring
  · have hx' : ∀ v, x v * x v = 1 := sign_mul_self hx
    rw [deficit_identity C hS _ hC x hx' (2 * t + 1) rfl, form_eq_two_halfForm C hS hdiag x,
      Fintype.card_fin, hn]
    ring

end Quadratic.Conference
