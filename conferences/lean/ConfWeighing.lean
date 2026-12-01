import Mathlib

/-!
# Conference / weighing matrices: the common core (local fields, integrality bound, deficit)

Notes: `work/lean_conf/notes.md`.

This file is the unified normalisation of `work/wang_adapt/notes.md` §0: a symmetric matrix `W` with
`W * W = w • 1`, a sign vector `x`, and the *local field* `s_v = x_v (W x)_v`.  Both our conference
matrices (`W = C`, `w = d`, paper §9, `sections/conference.tex`) and Wang's fully frustrated cube
(`W = A_n`, `w = n`, arXiv 2611.14906) are instances.

* `sum_field`        : `Σ_v s_v = xᵀ W x`.
* `sum_field_sq`     : `Σ_v s_v² = w · N`  (`N = |ι|`; paper: `Σ s_v² = n d`; Wang (2.1)).
* `field_modEq`      : entries in `{0,±1}` ⇒ `s_v ≡ w (mod 2)`  (Wang Lemma 3.1, first claim).
* `odd_mul_odd_nonneg`: odd `t, a` ⇒ `(t − a)(t − a − 2) ≥ 0`  (Momihara–Suda step, Prop. MS).
* `odd_sq_bound`, `odd_sq_bound_eq_iff`: for `s_v − r` odd and `Σ s_v² = Nw`,
  `2 r Σ s_v ≤ Nw + N(r² − 1)`, with equality iff every `s_v ∈ {r − 1, r + 1}`
  (Prop. MS with `r = m = a + 1`; Wang Lemma 3.1 / (1.1)).
* `two_valued_count`  : if all `s_v ∈ {r ± 1}` then `4 r · #{s_v = r + 1} = Σ s_v² − N (r − 1)²`
  (Wang's proportion `[n − (r−1)²]/(4r)`; Prop. symeq's `|V₊| = n(d − a²)/(4m)`).
* `form_bound`, `form_bound_eq_iff`: the two previous items for `W` itself.
* `deficit_identity`  : `Σ_v (s_v − t)² = 2 N w − 2 t · xᵀ W x` whenever `t² = w` (Prop. regdef).
* `deficit_eq_projection`: `Σ_v (s_v − t)² = t² ‖x − W x / t‖² = 4 t² ‖P₋ x‖²`.
* `form_le_of_sq`     : `xᵀ W x ≤ t N` for `t > 0`, `t² = w` (spectral / Bialostocki bound).
* `eigen_of_form_eq`  : equality `xᵀ W x = t N` forces `W x = t x` (Rayleigh equality; Wang Prop. 5.4).
-/

open Matrix Finset

namespace Quadratic.Conference

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Ring

variable {R : Type*} [CommRing R]

/-- The local field `s_v = x_v (W x)_v` (our `s_v`; Wang's `h(x) = f(x)(Γ_w f)(x)`). -/
def field (W : Matrix ι ι R) (x : ι → R) (v : ι) : R := x v * (W *ᵥ x) v

theorem sum_field (W : Matrix ι ι R) (x : ι → R) : ∑ v, field W x v = x ⬝ᵥ (W *ᵥ x) := rfl

lemma symm_apply {W : Matrix ι ι R} (hS : Wᵀ = W) (a b : ι) : W a b = W b a := by
  rw [← transpose_apply W b a, hS]

/-- `‖W x‖² = w ‖x‖²` for symmetric `W` with `W² = w I`. -/
theorem mulVec_dot_self (W : Matrix ι ι R) (hS : Wᵀ = W) (w : R) (hsq : W * W = w • 1)
    (x : ι → R) : (W *ᵥ x) ⬝ᵥ (W *ᵥ x) = w * (x ⬝ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hS, mulVec_mulVec, hsq, smul_mulVec, one_mulVec,
    smul_dotProduct, smul_eq_mul]

lemma dot_self_of_sign {x : ι → R} (hx : ∀ v, x v * x v = 1) :
    x ⬝ᵥ x = (Fintype.card ι : R) := by
  simp [dotProduct, hx]

/-- Second moment of the local field: `Σ_v s_v² = w N`. -/
theorem sum_field_sq (W : Matrix ι ι R) (hS : Wᵀ = W) (w : R) (hsq : W * W = w • 1)
    (x : ι → R) (hx : ∀ v, x v * x v = 1) :
    ∑ v, field W x v ^ 2 = w * Fintype.card ι := by
  have h1 : ∀ v, field W x v ^ 2 = (W *ᵥ x) v * (W *ᵥ x) v := fun v => by
    unfold field
    calc (x v * (W *ᵥ x) v) ^ 2 = (x v * x v) * ((W *ᵥ x) v * (W *ᵥ x) v) := by ring
      _ = _ := by rw [hx v, one_mul]
  simp_rw [h1]
  change (W *ᵥ x) ⬝ᵥ (W *ᵥ x) = _
  rw [mulVec_dot_self W hS w hsq, dot_self_of_sign hx]

/-- **Deficit identity** (Prop. regdef): for `t² = w`,
`Σ_v (s_v − t)² = 2 N w − 2 t · xᵀ W x`. -/
theorem deficit_identity (W : Matrix ι ι R) (hS : Wᵀ = W) (w : R) (hsq : W * W = w • 1)
    (x : ι → R) (hx : ∀ v, x v * x v = 1) (t : R) (ht : t ^ 2 = w) :
    ∑ v, (field W x v - t) ^ 2 = 2 * Fintype.card ι * w - 2 * t * (x ⬝ᵥ (W *ᵥ x)) := by
  have e : ∀ v, (field W x v - t) ^ 2 = field W x v ^ 2 - 2 * t * field W x v + t ^ 2 :=
    fun v => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  rw [sum_field_sq W hS w hsq x hx, sum_field, ht]
  ring

end Ring

section Field

variable {K : Type*} [Field K]

/-- The deficit is `t²‖x − Wx/t‖² = 4t²‖P₋x‖²` with `P₋x = (x − Wx/t)/2`
(Prop. regdef, first sentence). -/
theorem deficit_eq_projection (W : Matrix ι ι K) (x : ι → K) (hx : ∀ v, x v * x v = 1)
    (t : K) (ht : t ≠ 0) :
    ∑ v, (field W x v - t) ^ 2 = t ^ 2 * ∑ v, (x v - (W *ᵥ x) v / t) ^ 2 := by
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  unfold field
  have h := hx v
  calc (x v * (W *ᵥ x) v - t) ^ 2 = (x v * x v) * (x v * (W *ᵥ x) v - t) ^ 2 := by
        rw [h, one_mul]
    _ = ((x v * x v) * (W *ᵥ x) v - t * x v) ^ 2 := by ring
    _ = ((W *ᵥ x) v - t * x v) ^ 2 := by rw [h, one_mul]
    _ = t ^ 2 * (x v - (W *ᵥ x) v / t) ^ 2 := by field_simp; ring

end Field

section Real

/-- Spectral bound: `xᵀ W x ≤ t N` for `t > 0` with `t² = w`. -/
theorem form_le_of_sq (W : Matrix ι ι ℝ) (hS : Wᵀ = W) (w : ℝ) (hsq : W * W = w • 1)
    (x : ι → ℝ) (hx : ∀ v, x v * x v = 1) (t : ℝ) (ht0 : 0 < t) (ht : t ^ 2 = w) :
    x ⬝ᵥ (W *ᵥ x) ≤ t * Fintype.card ι := by
  have h := deficit_identity W hS w hsq x hx t ht
  have h0 : 0 ≤ ∑ v, (field W x v - t) ^ 2 := sum_nonneg fun v _ => sq_nonneg _
  rw [h, ← ht] at h0
  nlinarith

/-- Rayleigh equality: if `xᵀ W x = t N` (with `t² = w`, `t ≠ 0`... any `t`) then every local
field equals `t`, i.e. `W x = t x`. -/
theorem field_eq_of_form_eq (W : Matrix ι ι ℝ) (hS : Wᵀ = W) (w : ℝ) (hsq : W * W = w • 1)
    (x : ι → ℝ) (hx : ∀ v, x v * x v = 1) (t : ℝ) (ht : t ^ 2 = w)
    (heq : x ⬝ᵥ (W *ᵥ x) = t * Fintype.card ι) : ∀ v, field W x v = t := by
  have h := deficit_identity W hS w hsq x hx t ht
  rw [heq, ← ht] at h
  have h0 : ∑ v, (field W x v - t) ^ 2 = 0 := by rw [h]; ring
  rw [sum_eq_zero_iff_of_nonneg (fun v _ => sq_nonneg _)] at h0
  intro v
  have := h0 v (mem_univ v)
  nlinarith [sq_nonneg (field W x v - t)]

theorem eigen_of_form_eq (W : Matrix ι ι ℝ) (hS : Wᵀ = W) (w : ℝ) (hsq : W * W = w • 1)
    (x : ι → ℝ) (hx : ∀ v, x v * x v = 1) (t : ℝ) (ht : t ^ 2 = w)
    (heq : x ⬝ᵥ (W *ᵥ x) = t * Fintype.card ι) : W *ᵥ x = t • x := by
  funext v
  have h := field_eq_of_form_eq W hS w hsq x hx t ht heq v
  unfold field at h
  calc (W *ᵥ x) v = (x v * x v) * (W *ᵥ x) v := by rw [hx v, one_mul]
    _ = x v * (x v * (W *ᵥ x) v) := by ring
    _ = (t • x) v := by rw [h, Pi.smul_apply, smul_eq_mul]; ring

end Real

section Int

/-- Momihara–Suda step: `(t − a)(t − a − 2) ≥ 0` for odd integers `t`, `a`. -/
theorem odd_mul_odd_nonneg (t a : ℤ) (ht : Odd t) (ha : Odd a) : 0 ≤ (t - a) * (t - a - 2) := by
  obtain ⟨p, rfl⟩ := ht
  obtain ⟨q, rfl⟩ := ha
  have e : (2 * p + 1 - (2 * q + 1)) * (2 * p + 1 - (2 * q + 1) - 2) = 4 * ((p - q) * (p - q - 1)) :=
    by ring
  rw [e]
  rcases le_or_gt (p - q) 0 with h | h
  · nlinarith
  · nlinarith

lemma one_le_sq_of_odd {z : ℤ} (hz : Odd z) : 0 ≤ z ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := hz
  rcases le_or_gt 0 k with h | h
  · nlinarith
  · nlinarith

lemma sq_sub_one_eq_zero_iff (s r : ℤ) : (s - r) ^ 2 - 1 = 0 ↔ s = r - 1 ∨ s = r + 1 := by
  have e : (s - r) ^ 2 - 1 = (s - (r - 1)) * (s - (r + 1)) := by ring
  rw [e, mul_eq_zero, sub_eq_zero, sub_eq_zero]

lemma sum_sq_sub_one (s : ι → ℤ) (r : ℤ) :
    ∑ v, ((s v - r) ^ 2 - 1) = ∑ v, s v ^ 2 - 2 * r * ∑ v, s v + Fintype.card ι * (r ^ 2 - 1) := by
  have e : ∀ v, (s v - r) ^ 2 - 1 = s v ^ 2 - 2 * r * s v + (r ^ 2 - 1) := fun v => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **Integrality bound** (Momihara–Suda, Prop. MS; Wang Lemma 3.1): if every `s_v − r` is odd
and `Σ s_v² = Nw`, then `2 r Σ s_v ≤ Nw + N (r² − 1)`. -/
theorem odd_sq_bound (s : ι → ℤ) (r S2 : ℤ) (hodd : ∀ v, Odd (s v - r))
    (hsq : ∑ v, s v ^ 2 = S2) :
    2 * r * ∑ v, s v ≤ S2 + Fintype.card ι * (r ^ 2 - 1) := by
  have h0 : 0 ≤ ∑ v, ((s v - r) ^ 2 - 1) := sum_nonneg fun v _ => one_le_sq_of_odd (hodd v)
  rw [sum_sq_sub_one, hsq] at h0
  linarith

/-- Equality case: all fields in `{r − 1, r + 1}`. -/
theorem odd_sq_bound_eq_iff (s : ι → ℤ) (r S2 : ℤ) (hodd : ∀ v, Odd (s v - r))
    (hsq : ∑ v, s v ^ 2 = S2) :
    2 * r * ∑ v, s v = S2 + Fintype.card ι * (r ^ 2 - 1) ↔ ∀ v, s v = r - 1 ∨ s v = r + 1 := by
  have key : 2 * r * ∑ v, s v = S2 + Fintype.card ι * (r ^ 2 - 1) ↔
      ∑ v, ((s v - r) ^ 2 - 1) = 0 := by
    rw [sum_sq_sub_one, hsq]; constructor <;> intro h <;> linarith
  rw [key, sum_eq_zero_iff_of_nonneg fun v _ => one_le_sq_of_odd (hodd v)]
  simp only [mem_univ, true_implies, sq_sub_one_eq_zero_iff]

/-- Two-valued fields: `4 r · #{s_v = r + 1} = Σ s_v² − N (r − 1)²`. -/
theorem two_valued_count (s : ι → ℤ) (r : ℤ) (h : ∀ v, s v = r - 1 ∨ s v = r + 1) :
    4 * r * ((univ.filter fun v => s v = r + 1).card : ℤ) =
      ∑ v, s v ^ 2 - Fintype.card ι * (r - 1) ^ 2 := by
  have e : ∀ v, s v ^ 2 = (r - 1) ^ 2 + 4 * r * (if s v = r + 1 then 1 else 0) := fun v => by
    rcases h v with h1 | h1
    · by_cases hr : r - 1 = r + 1
      · rw [h1, if_pos hr]; linarith
      · rw [h1, if_neg hr]; ring
    · rw [h1, if_pos rfl]; ring
  simp only [e, sum_add_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- Entries in `{0, ±1}`. -/
def IsTernary (W : Matrix ι ι ℤ) : Prop := ∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1

/-- `Σ_j W_vj² = w` (the diagonal of `W² = w I`). -/
theorem row_sq_sum (W : Matrix ι ι ℤ) (hS : Wᵀ = W) (w : ℤ) (hsq : W * W = w • 1) (v : ι) :
    ∑ j, W v j * W v j = w := by
  have h := congrFun (congrFun hsq v) v
  rw [Matrix.mul_apply] at h
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  rw [symm_apply hS j v]

/-- Parity of the local field: `s_v ≡ w (mod 2)` (Wang Lemma 3.1: `h(x) ≡ n`). -/
theorem field_modEq (W : Matrix ι ι ℤ) (hT : IsTernary W) (hS : Wᵀ = W) (w : ℤ)
    (hsq : W * W = w • 1) (x : ι → ℤ) (hx : ∀ v, x v = 1 ∨ x v = -1) (v : ι) :
    field W x v ≡ w [ZMOD 2] := by
  rw [Int.modEq_iff_dvd, ← row_sq_sum W hS w hsq v]
  unfold field
  simp only [mulVec, dotProduct, mul_sum, ← sum_sub_distrib]
  refine dvd_sum fun j _ => ?_
  rcases hx v with h1 | h1 <;> rcases hT v j with h2 | h2 | h2 <;> rcases hx j with h3 | h3 <;>
    rw [h1, h2, h3] <;> norm_num

lemma sign_mul_self {x : ι → ℤ} (hx : ∀ v, x v = 1 ∨ x v = -1) (v : ι) : x v * x v = 1 := by
  rcases hx v with h | h <;> rw [h] <;> norm_num

/-- **The integrality bound for `W`** (Prop. MS / Wang (1.1)): if `r ≢ w (mod 2)` then
`2 r · xᵀ W x ≤ N (w + r² − 1)`. -/
theorem form_bound (W : Matrix ι ι ℤ) (hT : IsTernary W) (hS : Wᵀ = W) (w : ℤ)
    (hsq : W * W = w • 1) (x : ι → ℤ) (hx : ∀ v, x v = 1 ∨ x v = -1) (r : ℤ) (hr : Odd (w - r)) :
    2 * r * (x ⬝ᵥ (W *ᵥ x)) ≤ Fintype.card ι * (w + r ^ 2 - 1) := by
  have hodd : ∀ v, Odd (field W x v - r) := fun v => by
    obtain ⟨c, hc⟩ := (Int.modEq_iff_dvd.mp (field_modEq W hT hS w hsq x hx v))
    obtain ⟨k, hk⟩ := hr
    exact ⟨k - c, by linarith⟩
  have := odd_sq_bound (field W x) r _ hodd (sum_field_sq W hS w hsq x (sign_mul_self hx))
  rw [sum_field] at this
  linarith

theorem form_bound_eq_iff (W : Matrix ι ι ℤ) (hT : IsTernary W) (hS : Wᵀ = W) (w : ℤ)
    (hsq : W * W = w • 1) (x : ι → ℤ) (hx : ∀ v, x v = 1 ∨ x v = -1) (r : ℤ)
    (hr : Odd (w - r)) :
    2 * r * (x ⬝ᵥ (W *ᵥ x)) = Fintype.card ι * (w + r ^ 2 - 1) ↔
      ∀ v, field W x v = r - 1 ∨ field W x v = r + 1 := by
  have hodd : ∀ v, Odd (field W x v - r) := fun v => by
    obtain ⟨c, hc⟩ := (Int.modEq_iff_dvd.mp (field_modEq W hT hS w hsq x hx v))
    obtain ⟨k, hk⟩ := hr
    exact ⟨k - c, by linarith⟩
  rw [← odd_sq_bound_eq_iff (field W x) r _ hodd (sum_field_sq W hS w hsq x (sign_mul_self hx)),
    sum_field]
  constructor <;> intro h <;> linarith

end Int

end Quadratic.Conference
