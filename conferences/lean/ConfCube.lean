import Mathlib
import ConfWeighing
import ConfParity

/-!
# Wang's fully frustrated cube: canonical signing, Clifford relations, `A_n² = n I`,
# the parity bound (1.1), identity (2.2) and the "powers of four" half of Prop. 5.4

Source: L. Wang, *The frustration index of fully frustrated hypercubes*, arXiv 2611.14906, §2, §3.1,
§5 (text: `work/frames_survey/refs/2611.14906.txt`).  Notes: `work/lean_conf/notes.md`.

Vertices of `Q_d` are `x : Fin d → Bool`.  Wang's canonical signing: the edge `x — x ⊕ e_i` has sign
`(−1)^{Σ_{j<i} x_j}`; `Γ_i` is the signed adjacency in direction `i`, `P_d` the parity operator.

* `Γ_sq`, `Γ_anticomm`, `Γ_transpose`, `Γ_par_anticomm` : `Γ_i² = I`, `Γ_iΓ_j = −Γ_jΓ_i` (`i ≠ j`),
  `Γ_iᵀ = Γ_i`, `Γ_i P_d = −P_d Γ_i`  (the Clifford relations; Wang §2).
* `Γw_sq`  : `Γ_w² = ‖w‖² I` (Wang (2.1)).   `Acube_sq` : `A_d² = d I`.
* `Acube_cons` : Huang's recursion `A_{d+1} = [[A_d, I], [I, −A_d]]` (first bit indexes the blocks).
* `Acube_ternary`, `Acube_transpose`, `card_V` : entries in `{0,±1}`, symmetric, `|V| = 2^d`.
* `cube_field_modEq`, `cube_form_bound`, `cube_form_bound_eq_iff` : Wang Lemma 3.1 / (1.1).
* `two_mul_negEdges` : `xᵀ A x = d 2^d − 4 · #(negative edges after switching by x)` (Wang (1.4)).
* `Fcube` (the frustration index `F_d`), `Fcube_bound` : (1.1) `8 r F_d ≥ 2^d (2 r d − d − r² + 1)`
  for `r > 0` of parity opposite to `d`;  `Fcube_spectral` : `F_d ≥ (d − √d) 2^{d−2}` (Bialostocki).
* `Γ_form_A` : (2.2) `(Γ_j s)ᵀ A_d s = 2^d` for Boolean `s`.
* `dvd_two_pow_of_eigen`, `pow_four_of_spectral_attained` : if the spectral bound is attained
  (`sᵀ A s = √d · 2^d`) then `d` is a power of four (Prop. 5.4, "only if").
-/

open Matrix Finset

namespace Quadratic.Conference.Cube

/-- Vertices of the `d`-cube. -/
abbrev V (d : ℕ) := Fin d → Bool

variable {d : ℕ}

/-- `x ⊕ e_i`. -/
def flip (i : Fin d) (x : V d) : V d := Function.update x i (!x i)

@[simp] lemma flip_apply_self (i : Fin d) (x : V d) : flip i x i = !x i := by simp [flip]

lemma flip_apply_ne {i k : Fin d} (h : k ≠ i) (x : V d) : flip i x k = x k := by
  simp [flip, Function.update_apply, h]

@[simp] lemma flip_flip (i : Fin d) (x : V d) : flip i (flip i x) = x := by
  funext k; by_cases h : k = i
  · subst h; simp
  · rw [flip_apply_ne h, flip_apply_ne h]

lemma flip_comm (i j : Fin d) (x : V d) : flip i (flip j x) = flip j (flip i x) := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j
  · subst hi; subst hj; rfl
  · subst hi; rw [flip_apply_self, flip_apply_ne hj, flip_apply_ne hj, flip_apply_self]
  · subst hj; rw [flip_apply_ne hi, flip_apply_self, flip_apply_self, flip_apply_ne hi]
  · rw [flip_apply_ne hi, flip_apply_ne hj, flip_apply_ne hj, flip_apply_ne hi]

lemma flip_eq_flip_iff {i j : Fin d} (x : V d) : flip i x = flip j x ↔ i = j := by
  constructor
  · intro h
    by_contra hij
    have := congrFun h i
    rw [flip_apply_self, flip_apply_ne hij] at this
    cases hx : x i <;> simp [hx] at this
  · rintro rfl; rfl

lemma eq_flip_iff {i : Fin d} (x y : V d) : y = flip i x ↔ x = flip i y := by
  constructor <;> rintro rfl <;> simp

variable {R : Type*} [CommRing R]

/-- Edge sign factor. -/
def sgnFac (i k : Fin d) (b : Bool) : R := if k < i ∧ b = true then -1 else 1

/-- Canonical sign `(−1)^{Σ_{j<i} x_j}` of the edge `x — x ⊕ e_i`. -/
def sgn (i : Fin d) (x : V d) : R := ∏ k, (sgnFac i k (x k) : R)

/-- Parity `(−1)^{|x|}`. -/
def par (x : V d) : R := ∏ k, (if x k = true then (-1 : R) else 1)

lemma prod_flip (f : Fin d → Bool → R) (i : Fin d) (x : V d) :
    (∏ k, f k (flip i x k)) * f i (x i) = (∏ k, f k (x k)) * f i (!x i) := by
  rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i (fun k => f k (x k))]
  have : ∏ k ∈ ({i} : Finset (Fin d))ᶜ, f k (flip i x k) = ∏ k ∈ ({i} : Finset (Fin d))ᶜ, f k (x k) :=
    prod_congr rfl fun k hk => by
      rw [flip_apply_ne (by simpa using hk)]
  rw [this, flip_apply_self]
  ring

lemma sgn_flip (i j : Fin d) (x : V d) :
    (sgn j (flip i x) : R) = if i < j then -sgn j x else sgn j x := by
  have h := prod_flip (fun k b => (sgnFac j k b : R)) i x
  simp only [sgn] at h ⊢
  by_cases hij : i < j <;> cases hx : x i <;> simp [sgnFac, hij, hx] at h ⊢ <;>
    first | linear_combination h | linear_combination -h

lemma sgn_mul_self (i : Fin d) (x : V d) : (sgn i x : R) * sgn i x = 1 := by
  rw [sgn, ← prod_mul_distrib]
  exact prod_eq_one fun k _ => by unfold sgnFac; split_ifs <;> norm_num

lemma par_flip (i : Fin d) (x : V d) : (par (flip i x) : R) = -par x := by
  have h := prod_flip (fun k b => if b = true then (-1 : R) else 1) i x
  simp only [par] at h ⊢
  cases hx : x i <;> simp [hx] at h ⊢ <;> first | linear_combination h | linear_combination -h

/-- Signed adjacency in direction `i`: `(Γ_i f)(x) = sgn_i(x) f(x ⊕ e_i)`. -/
def Γ (i : Fin d) : Matrix (V d) (V d) R := Matrix.of fun x y => if y = flip i x then sgn i x else 0

/-- The parity operator `P_d`. -/
def Pd (d : ℕ) : Matrix (V d) (V d) R := diagonal fun x => par x

lemma Γ_apply (i : Fin d) (x y : V d) :
    (Γ i : Matrix (V d) (V d) R) x y = if y = flip i x then sgn i x else 0 := rfl

lemma Γ_mulVec (i : Fin d) (f : V d → R) (x : V d) :
    ((Γ i : Matrix (V d) (V d) R) *ᵥ f) x = sgn i x * f (flip i x) := by
  simp [Γ, mulVec, dotProduct, ite_mul, sum_ite_eq']

lemma Γ_mul_apply (i j : Fin d) (x y : V d) :
    ((Γ i * Γ j : Matrix (V d) (V d) R)) x y =
      if y = flip j (flip i x) then (sgn i x : R) * sgn j (flip i x) else 0 := by
  simp only [Matrix.mul_apply, Γ, of_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  split_ifs <;> simp

theorem Γ_sq (i : Fin d) : (Γ i : Matrix (V d) (V d) R) * Γ i = 1 := by
  ext x y
  rw [Γ_mul_apply, flip_flip, sgn_flip, if_neg (lt_irrefl i), sgn_mul_self, Matrix.one_apply]
  by_cases h : y = x
  · simp [h]
  · simp [h, Ne.symm h]

theorem Γ_anticomm {i j : Fin d} (hij : i ≠ j) :
    (Γ i : Matrix (V d) (V d) R) * Γ j = -(Γ j * Γ i) := by
  ext x y
  rw [Matrix.neg_apply, Γ_mul_apply, Γ_mul_apply, flip_comm j i]
  split_ifs
  · rw [sgn_flip, sgn_flip]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [if_pos h, if_neg (not_lt.mpr h.le)]; ring
    · rw [if_neg (not_lt.mpr h.le), if_pos h]; ring
  · simp

theorem Γ_transpose (i : Fin d) : (Γ i : Matrix (V d) (V d) R)ᵀ = Γ i := by
  ext x y
  rw [transpose_apply, Γ_apply, Γ_apply]
  by_cases h : y = flip i x
  · subst h; simp [sgn_flip]
  · rw [if_neg h, if_neg (fun h' => h ((eq_flip_iff y x).mp h'))]

theorem Γ_par_anticomm (i : Fin d) :
    (Γ i : Matrix (V d) (V d) R) * Pd d = -(Pd d * Γ i) := by
  ext x y
  rw [Pd, Matrix.neg_apply, mul_diagonal, diagonal_mul, Γ_apply]
  split_ifs with h
  · subst h; rw [par_flip]; ring
  · simp

/-- Weighted signed adjacency `Γ_w = Σ_i w_i Γ_i`. -/
def Γw (w : Fin d → R) : Matrix (V d) (V d) R := ∑ i, w i • Γ i

/-- The signed adjacency matrix `A_d` of the fully frustrated `d`-cube (canonical signing). -/
def Acube (d : ℕ) : Matrix (V d) (V d) R := ∑ i, Γ i

/-- **Wang (2.1)**: `Γ_w² = ‖w‖² I`. -/
theorem Γw_sq (w : Fin d → R) : (Γw w : Matrix (V d) (V d) R) * Γw w = (∑ i, w i ^ 2) • 1 := by
  rw [Γw, sum_mul_sum, Quadratic.Conference.sum_sum_split]
  have hdiag : ∀ i, w i • (Γ i : Matrix (V d) (V d) R) * (w i • Γ i) = (w i ^ 2) • 1 := fun i => by
    rw [smul_mul_smul_comm, Γ_sq, sq]
  have hoff : ∀ i j : Fin d, (if i < j then w i • (Γ i : Matrix (V d) (V d) R) * (w j • Γ j) +
      w j • Γ j * (w i • Γ i) else 0) = 0 := fun i j => by
    split_ifs with h
    · rw [smul_mul_smul_comm, smul_mul_smul_comm, Γ_anticomm h.ne, mul_comm (w j), smul_neg,
        neg_add_cancel]
    · rfl
  simp only [hdiag, hoff, sum_const_zero, add_zero, sum_smul]

theorem Acube_eq_Γw (d : ℕ) : (Acube d : Matrix (V d) (V d) R) = Γw (fun _ => 1) := by
  simp [Acube, Γw]

/-- **Huang / Wang**: `A_d² = d I`. -/
theorem Acube_sq (d : ℕ) : (Acube d : Matrix (V d) (V d) R) * Acube d = (d : R) • 1 := by
  rw [Acube_eq_Γw, Γw_sq]
  simp

theorem Acube_transpose (d : ℕ) : (Acube d : Matrix (V d) (V d) R)ᵀ = Acube d := by
  rw [Acube, transpose_sum]
  simp only [Γ_transpose]

theorem Acube_apply (x y : V d) :
    (Acube d : Matrix (V d) (V d) R) x y = ∑ i, if y = flip i x then sgn i x else 0 := by
  simp [Acube, Matrix.sum_apply, Γ_apply]

theorem Acube_mulVec (f : V d → R) (x : V d) :
    ((Acube d : Matrix (V d) (V d) R) *ᵥ f) x = ∑ i, sgn i x * f (flip i x) := by
  simp [Acube, sum_mulVec, Finset.sum_apply, Γ_mulVec]

lemma sgn_int (i : Fin d) (x : V d) : (sgn i x : ℤ) = 1 ∨ (sgn i x : ℤ) = -1 :=
  Int.eq_one_or_neg_one_of_mul_eq_one (sgn_mul_self i x)

theorem Acube_ternary (d : ℕ) : IsTernary (Acube d : Matrix (V d) (V d) ℤ) := by
  intro x y
  rw [Acube_apply]
  by_cases h : ∃ i, y = flip i x
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single i]
    · rw [if_pos hi]; rcases sgn_int i x with h | h <;> simp [h]
    · intro j _ hj; rw [if_neg]; rw [hi, flip_eq_flip_iff]; exact Ne.symm hj
    · simp
  · push_neg at h
    left
    exact sum_eq_zero fun i _ => if_neg (h i)

theorem card_V (d : ℕ) : Fintype.card (V d) = 2 ^ d := by simp

/-! ### Huang's recursive block form -/

lemma flip_zero_cons (b : Bool) (y : V d) :
    flip (0 : Fin (d + 1)) (Fin.cons b y : V (d + 1)) = Fin.cons (!b) y := by
  simp [flip, Fin.update_cons_zero]

lemma flip_succ_cons (i : Fin d) (b : Bool) (y : V d) :
    flip i.succ (Fin.cons b y : V (d + 1)) = Fin.cons b (flip i y) := by
  simp [flip, Fin.cons_update]

lemma sgn_zero (x : V (d + 1)) : (sgn 0 x : R) = 1 := by
  simp [sgn, sgnFac]

lemma sgn_succ_cons (i : Fin d) (b : Bool) (y : V d) :
    (sgn i.succ (Fin.cons b y : V (d + 1)) : R) = (if b = true then -1 else 1) * sgn i y := by
  simp [sgn, sgnFac, Fin.prod_univ_succ, Fin.succ_pos]

/-- **Huang's recursion** `A_{d+1} = [[A_d, I], [I, −A_d]]` in entry form, the first bit `b`
indexing the blocks (`b = false` the top block). -/
theorem Acube_cons (b b' : Bool) (y y' : V d) :
    (Acube (d + 1) : Matrix (V (d + 1)) (V (d + 1)) R) (Fin.cons b y) (Fin.cons b' y') =
      (if b' = b then (if b = true then -1 else 1) * Acube d y y' else 0) +
        (if b' = !b ∧ y' = y then 1 else 0) := by
  rw [Acube_apply, Fin.sum_univ_succ, add_comm]
  congr 1
  · simp only [flip_succ_cons, sgn_succ_cons, Fin.cons_inj, Acube_apply]
    by_cases hb : b' = b
    · simp only [hb, true_and, if_true]
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    · simp [hb]
  · simp only [flip_zero_cons, sgn_zero, Fin.cons_inj]

/-! ### Local fields, negative edges, the frustration index -/

variable (d)

theorem cube_field_modEq (x : V d → ℤ) (hx : ∀ v, x v = 1 ∨ x v = -1) (v : V d) :
    field (Acube d) x v ≡ d [ZMOD 2] :=
  field_modEq _ (Acube_ternary d) (Acube_transpose d) _ (Acube_sq d) x hx v

theorem cube_sum_field_sq (x : V d → ℤ) (hx : ∀ v, x v = 1 ∨ x v = -1) :
    ∑ v, field (Acube d) x v ^ 2 = d * 2 ^ d := by
  rw [sum_field_sq _ (Acube_transpose d) _ (Acube_sq d) x (sign_mul_self hx), card_V]; push_cast; ring

/-- **Wang Lemma 3.1 / (1.1)**, form version: `r` of parity opposite to `d` gives
`2 r · xᵀ A_d x ≤ 2^d (d + r² − 1)`. -/
theorem cube_form_bound (x : V d → ℤ) (hx : ∀ v, x v = 1 ∨ x v = -1) (r : ℤ) (hr : Odd (d - r)) :
    2 * r * (x ⬝ᵥ (Acube d *ᵥ x)) ≤ 2 ^ d * (d + r ^ 2 - 1) := by
  have := form_bound _ (Acube_ternary d) (Acube_transpose d) _ (Acube_sq d) x hx r hr
  rw [card_V] at this; exact_mod_cast this

/-- Equality in (1.1) iff every local field is `r ± 1`. -/
theorem cube_form_bound_eq_iff (x : V d → ℤ) (hx : ∀ v, x v = 1 ∨ x v = -1) (r : ℤ)
    (hr : Odd (d - r)) :
    2 * r * (x ⬝ᵥ (Acube d *ᵥ x)) = 2 ^ d * (d + r ^ 2 - 1) ↔
      ∀ v, field (Acube d) x v = r - 1 ∨ field (Acube d) x v = r + 1 := by
  have := form_bound_eq_iff _ (Acube_ternary d) (Acube_transpose d) _ (Acube_sq d) x hx r hr
  rw [card_V] at this; push_cast at this; exact this

/-- The switched sign of the edge `x — x ⊕ e_i`. -/
def edgeSign (x : V d → ℤ) (v : V d) (i : Fin d) : ℤ := x v * sgn i v * x (flip i v)

/-- Number of negative edges after switching by `x` (each edge counted once, from its endpoint
with bit `i` equal to `false`). -/
def negEdges (x : V d → ℤ) : ℕ :=
  (univ.filter fun p : V d × Fin d => p.1 p.2 = false ∧ edgeSign d x p.1 p.2 = -1).card

variable {d}

lemma edgeSign_flip (x : V d → ℤ) (v : V d) (i : Fin d) :
    edgeSign d x (flip i v) i = edgeSign d x v i := by
  simp only [edgeSign, flip_flip, sgn_flip, lt_irrefl, if_false]; ring

lemma edgeSign_sign (x : V d → ℤ) (hx : ∀ v, x v = 1 ∨ x v = -1) (v : V d) (i : Fin d) :
    edgeSign d x v i = 1 ∨ edgeSign d x v i = -1 := by
  unfold edgeSign
  rcases hx v with h1 | h1 <;> rcases sgn_int i v with h2 | h2 <;> rcases hx (flip i v) with h3 | h3 <;>
    simp [h1, h2, h3]

/-- Each edge is seen from both endpoints: for `g` invariant under `v ↦ v ⊕ e_i`,
`Σ_v g v = 2 Σ_{v_i = false} g v`. -/
lemma sum_eq_two_mul_half (i : Fin d) (g : V d → ℤ) (hg : ∀ v, g (flip i v) = g v) :
    ∑ v, g v = 2 * ∑ v, if v i = false then g v else 0 := by
  have h1 : ∑ v, g v = ∑ v, (if v i = false then g v else 0) + ∑ v, (if v i = true then g v else 0) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun v _ => ?_; cases v i <;> simp
  have h2 : ∑ v, (if v i = true then g v else 0) = ∑ v, (if v i = false then g v else 0) := by
    have hinv : Function.Involutive (flip i) := flip_flip i
    rw [← Equiv.sum_comp (hinv.toPerm _) (fun v => if v i = true then g v else 0)]
    refine sum_congr rfl fun v _ => ?_
    simp only [Function.Involutive.coe_toPerm, flip_apply_self, hg]
    cases v i <;> simp
  rw [h1, h2]; ring

/-- **Wang (1.4)**: `xᵀ A_d x = d·2^d − 4 · negEdges x`. -/
theorem form_eq_negEdges (x : V d → ℤ) (hx : ∀ v, x v = 1 ∨ x v = -1) :
    x ⬝ᵥ (Acube d *ᵥ x) = d * 2 ^ d - 4 * negEdges d x := by
  have e1 : x ⬝ᵥ (Acube d *ᵥ x) = ∑ i, ∑ v, edgeSign d x v i := by
    simp only [dotProduct, Acube_mulVec, mul_sum, edgeSign]
    rw [sum_comm]; refine sum_congr rfl fun i _ => sum_congr rfl fun v _ => by ring
  have e2 : ∀ i, ∑ v, edgeSign d x v i =
      2 * ∑ v, (if v i = false then (1 - 2 * (if edgeSign d x v i = -1 then 1 else 0)) else 0) := by
    intro i
    rw [sum_eq_two_mul_half i _ (fun v => edgeSign_flip x v i)]
    congr 1; refine sum_congr rfl fun v _ => ?_
    by_cases h1 : v i = false
    · rw [if_pos h1, if_pos h1]
      rcases edgeSign_sign x hx v i with h | h <;> rw [h] <;> norm_num
    · simp [h1]
  have e3 : (negEdges d x : ℤ) = ∑ i, ∑ v, (if v i = false ∧ edgeSign d x v i = -1 then 1 else 0) := by
    rw [negEdges, ← sum_boole, Fintype.sum_prod_type, sum_comm]
  rw [e1, sum_congr rfl fun i _ => e2 i, e3]
  have e4 : ∀ i : Fin d, ∑ v : V d, (if v i = false then (1 : ℤ) else 0) = 2 ^ (d - 1) := by
    intro i
    have := sum_eq_two_mul_half i (fun _ => (1 : ℤ)) (fun _ => rfl)
    simp only [sum_const, card_univ, card_V, nsmul_eq_mul, mul_one] at this
    rcases d with _ | d
    · exact i.elim0
    · simp only [Nat.add_sub_cancel]; push_cast at this; rw [pow_succ] at this; linarith
  have e5 : ∀ i : Fin d, ∑ v : V d, (if v i = false then (1 - 2 * (if edgeSign d x v i = -1 then 1 else 0)) else (0 : ℤ)) =
      2 ^ (d - 1) - 2 * ∑ v, (if v i = false ∧ edgeSign d x v i = -1 then 1 else 0) := by
    intro i
    rw [← e4 i, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases h1 : v i = false <;> by_cases h2 : edgeSign d x v i = -1 <;> simp [h1, h2]
  simp only [e5, mul_sub, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum]
  rcases d with _ | d
  · simp
  · simp only [Nat.add_sub_cancel]; push_cast; ring

variable (d)

/-- Sign vector from a Boolean switching function. -/
def toSign (b : V d → Bool) : V d → ℤ := fun v => if b v then -1 else 1

lemma toSign_sign (b : V d → Bool) : ∀ v, toSign d b v = 1 ∨ toSign d b v = -1 := fun v => by
  unfold toSign; split_ifs <;> simp

/-- **The frustration index** `F_d`: minimum number of negative edges over all switchings. -/
def Fcube : ℕ := univ.inf' univ_nonempty fun b : V d → Bool => negEdges d (toSign d b)

theorem Fcube_le (b : V d → Bool) : Fcube d ≤ negEdges d (toSign d b) :=
  inf'_le _ (mem_univ b)

theorem Fcube_attained : ∃ b : V d → Bool, Fcube d = negEdges d (toSign d b) := by
  obtain ⟨b, _, hb⟩ := exists_mem_eq_inf' (univ_nonempty (α := V d → Bool))
    (fun b : V d → Bool => negEdges d (toSign d b))
  exact ⟨b, hb⟩

/-- **Wang (1.1)**: for `r > 0` of parity opposite to `d`,
`F_d ≥ (d − (d + r² − 1)/(2r)) 2^{d−2}`, written without division as
`8 r F_d ≥ 2^d (2 r d − d − r² + 1)`. -/
theorem Fcube_bound (r : ℤ) (hr0 : 0 < r) (hr : Odd (d - r)) :
    2 ^ d * (2 * r * d - d - r ^ 2 + 1) ≤ 8 * r * Fcube d := by
  obtain ⟨b, hb⟩ := Fcube_attained d
  have h1 := cube_form_bound d (toSign d b) (toSign_sign d b) r hr
  rw [form_eq_negEdges _ (toSign_sign d b)] at h1
  rw [hb]
  nlinarith

/-- The real `A_d` acts on an integer vector as the cast of the integer `A_d`. -/
lemma Acube_mulVec_cast (x : V d → ℤ) :
    (Acube d : Matrix (V d) (V d) ℝ) *ᵥ (fun v => (x v : ℝ)) =
      fun v => (((Acube d : Matrix (V d) (V d) ℤ) *ᵥ x) v : ℝ) := by
  funext v
  rw [Acube_mulVec, Acube_mulVec]
  simp only [sgn, sgnFac, Int.cast_sum, Int.cast_mul, Int.cast_prod, apply_ite (Int.cast : ℤ → ℝ),
    Int.cast_neg, Int.cast_one]

lemma dot_cast {ι : Type*} [Fintype ι] (x y : ι → ℤ) :
    (fun v => (x v : ℝ)) ⬝ᵥ (fun v => (y v : ℝ)) = ((x ⬝ᵥ y : ℤ) : ℝ) := by
  simp [dotProduct]

/-- **Bialostocki / spectral bound**: `F_d ≥ (d − √d) 2^{d−2}`, i.e. `4 F_d ≥ (d − √d) 2^d`. -/
theorem Fcube_spectral : ((d : ℝ) - Real.sqrt d) * 2 ^ d ≤ 4 * Fcube d := by
  obtain ⟨b, hb⟩ := Fcube_attained d
  rw [hb]
  have hx := toSign_sign d b
  have hform := form_eq_negEdges (toSign d b) hx
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  have hxR : ∀ v, ((toSign d b v : ℤ) : ℝ) * (toSign d b v : ℝ) = 1 := fun v => by
    rw [← Int.cast_mul, sign_mul_self hx v, Int.cast_one]
  have hb' := form_le_of_sq (Acube d : Matrix (V d) (V d) ℝ) (Acube_transpose d) (d : ℝ)
    (Acube_sq d) (fun v => (toSign d b v : ℝ)) hxR (Real.sqrt d)
    (Real.sqrt_pos.mpr (by exact_mod_cast hd)) (Real.sq_sqrt (by positivity))
  rw [Acube_mulVec_cast, dot_cast, hform, card_V] at hb'
  push_cast at hb'
  linarith

/-! ### Identity (2.2) and Proposition 5.4 ("only if") -/

variable {d}

lemma skew_form_zero {ι : Type*} [Fintype ι] (N : Matrix ι ι ℤ) (hN : Nᵀ = -N) (s : ι → ℤ) :
    s ⬝ᵥ (N *ᵥ s) = 0 := by
  have h : s ⬝ᵥ (N *ᵥ s) = s ⬝ᵥ (Nᵀ *ᵥ s) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  rw [hN, neg_mulVec, dotProduct_neg] at h
  linarith

/-- **Wang (2.2)**: `(Γ_j s)ᵀ A_d s = 2^d` for every Boolean `s`. -/
theorem Γ_form_A (j : Fin d) (s : V d → ℤ) (hs : ∀ v, s v = 1 ∨ s v = -1) :
    ((Γ j : Matrix (V d) (V d) ℤ) *ᵥ s) ⬝ᵥ (Acube d *ᵥ s) = 2 ^ d := by
  have e1 : ((Γ j : Matrix (V d) (V d) ℤ) *ᵥ s) ⬝ᵥ (Acube d *ᵥ s) =
      s ⬝ᵥ ((Γ j * Acube d) *ᵥ s) := by
    have key : ∀ (M : Matrix (V d) (V d) ℤ) (y : V d → ℤ), (M *ᵥ s) ⬝ᵥ y = s ⬝ᵥ (Mᵀ *ᵥ y) :=
      fun M y => by rw [dotProduct_mulVec s Mᵀ y, vecMul_transpose]
    rw [key, Γ_transpose, mulVec_mulVec]
  set N : Matrix (V d) (V d) ℤ := ∑ i ∈ univ.erase j, Γ j * Γ i with hN
  have e2 : (Γ j : Matrix (V d) (V d) ℤ) * Acube d = 1 + N := by
    rw [Acube, mul_sum, ← add_sum_erase _ _ (mem_univ j), Γ_sq]
  have hskew : Nᵀ = -N := by
    rw [hN, transpose_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [transpose_mul, Γ_transpose, Γ_transpose, Γ_anticomm (ne_of_mem_erase hi)]
  rw [e1, e2, add_mulVec, one_mulVec, dotProduct_add, skew_form_zero N hskew, add_zero,
    dot_self_of_sign (sign_mul_self hs), card_V]
  push_cast; ring

/-- An integral eigenvalue of `A_d` (`d ≥ 1`) on a Boolean vector divides `2^d`. -/
theorem dvd_two_pow_of_eigen (hd : 0 < d) (s : V d → ℤ) (hs : ∀ v, s v = 1 ∨ s v = -1) (r : ℤ)
    (hr : Acube d *ᵥ s = r • s) : r ∣ 2 ^ d := by
  have h := Γ_form_A ⟨0, hd⟩ s hs
  rw [hr, dotProduct_smul, smul_eq_mul] at h
  exact Dvd.intro _ h

/-- **Prop. 5.4, "only if"**: if a switching attains the spectral bound, `sᵀ A_d s = √d · 2^d`,
then `d` is a power of four. -/
theorem pow_four_of_spectral_attained (hd : 0 < d) (s : V d → ℤ) (hs : ∀ v, s v = 1 ∨ s v = -1)
    (heq : ((s ⬝ᵥ (Acube d *ᵥ s) : ℤ) : ℝ) = Real.sqrt d * 2 ^ d) : ∃ m : ℕ, d = 4 ^ m := by
  have hxR : ∀ v, ((s v : ℤ) : ℝ) * (s v : ℝ) = 1 := fun v => by
    rw [← Int.cast_mul, sign_mul_self hs v, Int.cast_one]
  have heq' : (fun v => (s v : ℝ)) ⬝ᵥ ((Acube d : Matrix (V d) (V d) ℝ) *ᵥ (fun v => (s v : ℝ))) =
      Real.sqrt d * Fintype.card (V d) := by
    rw [Acube_mulVec_cast, dot_cast, heq, card_V]; push_cast; ring
  have hf := field_eq_of_form_eq (Acube d : Matrix (V d) (V d) ℝ) (Acube_transpose d) (d : ℝ)
    (Acube_sq d) _ hxR (Real.sqrt d) (Real.sq_sqrt (by positivity)) heq'
  -- the common field value is an integer `m`
  set v₀ : V d := fun _ => false
  set m : ℤ := field (Acube d) s v₀ with hm
  have hfield : ∀ v, (field (Acube d : Matrix (V d) (V d) ℝ) (fun v => (s v : ℝ)) v) =
      ((field (Acube d) s v : ℤ) : ℝ) := fun v => by
    simp only [field, Acube_mulVec_cast, Int.cast_mul]
  have hsqrt : Real.sqrt d = m := by rw [← hf v₀, hfield, hm]
  have hall : ∀ v, field (Acube d) s v = m := fun v => by
    have := hf v; rw [hfield, hsqrt] at this; exact_mod_cast this
  have heig : Acube d *ᵥ s = m • s := by
    funext v
    have := hall v
    unfold field at this
    calc (Acube d *ᵥ s) v = (s v * s v) * (Acube d *ᵥ s) v := by rw [sign_mul_self hs v, one_mul]
      _ = s v * (s v * (Acube d *ᵥ s) v) := by ring
      _ = (m • s) v := by rw [this, Pi.smul_apply, smul_eq_mul]; ring
  have hdvd := dvd_two_pow_of_eigen hd s hs m heig
  have hm2 : (m : ℝ) ^ 2 = d := by rw [← hsqrt, Real.sq_sqrt (by positivity)]
  have hm2' : m ^ 2 = d := by exact_mod_cast hm2
  have hnat : m.natAbs ∣ 2 ^ d := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using this
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hnat
  refine ⟨k, ?_⟩
  have : (d : ℤ) = (m.natAbs : ℤ) ^ 2 := by rw [Int.natAbs_sq, hm2']
  rw [hk] at this
  have : d = (2 ^ k) ^ 2 := by exact_mod_cast this
  rw [this, ← pow_mul, mul_comm, pow_mul]; norm_num

end Quadratic.Conference.Cube
