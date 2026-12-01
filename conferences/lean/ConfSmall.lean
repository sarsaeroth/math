import Mathlib
import ConfRefinement

/-!
# Small exact instances: Wang's eigenfunction on `Q₄` and `F₄ = 8`

Source: Wang, arXiv 2611.14906, Lemma 2.1 (the Boolean eigenfunction `u` of `A₄` with eigenvalue
`2`, built from the perfect code `{000, 111}` of `Q₃`) and Prop. 5.4 (`F_n` attains the spectral
bound at powers of four; here `n = 4`).  The only finite check is `η3_code` (a `decide` over the 8
vertices of `Q₃`; kernel-checked, no `native_decide`).

* `η3_code`  : `{000,111}` is a perfect code in `Q₃`.
* `u4_sign`, `A4_u4` : `u = (g + η, g − η)` is Boolean and `A₄ u = 2 u`.
* `u4_refined_boolean` : the pair-refinement companion `v = (Γ₀ + Γ₁ − I) u` is Boolean.
* `F4` : `F₄ = 8 = (4 − √4)·2²`.
* `η7_code` : the Hamming code (syndrome `0`) is a perfect code in `Q₇` (`decide` over 128 vertices).
* `u8_sign`, `Γw_u8`, `w8_norm` : **Wang Lemma 3.2, second vector**: for `w = (3,1,1,1,1,1,1,1)`,
  `‖w‖² = 16` and `u = (g + η, g − η)` (`g = A₇ η`, `η` the Hamming code) is a Boolean
  eigenfunction of `Γ_w` with eigenvalue `4`.
-/

open Matrix Finset

namespace Quadratic.Conference.Cube

/-- Indicator of the perfect code `{000, 111}` in `Q₃`. -/
def η3 : V 3 → ℤ := fun x => if x = (fun _ => false) ∨ x = (fun _ => true) then 1 else 0

set_option maxRecDepth 4000 in
theorem η3_code : ∀ x : V 3, (η3 x = 1 → ∀ i, η3 (flip i x) = 0) ∧
    (η3 x = 0 → ∃ i, η3 (flip i x) = 1 ∧ ∀ j, η3 (flip j x) = 1 → j = i) := by
  decide

lemma η3_01 (x : V 3) : η3 x = 0 ∨ η3 x = 1 := by
  unfold η3; split_ifs <;> simp

/-- Wang's Boolean eigenfunction `u = (g + η, g − η)` on `Q₄`, `g = A₃ η`. -/
def u4 : V 4 → ℤ := fun z =>
  ((Acube 3 : Matrix (V 3) (V 3) ℤ) *ᵥ η3) (Fin.tail z) + (if z 0 = true then -1 else 1) * η3 (Fin.tail z)

theorem u4_sign (z : V 4) : u4 z = 1 ∨ u4 z = -1 := by
  have h := perfect_code_boolean η3 η3_01 (fun x => (η3_code x).1) (fun x => (η3_code x).2)
    (Fin.tail z)
  simp only at h
  unfold u4
  by_cases hz : z 0 = true
  · rw [if_pos hz]
    rcases h.2 with h' | h'
    · left; linarith
    · right; linarith
  · rw [if_neg hz]
    rcases h.1 with h' | h'
    · left; linarith
    · right; linarith

lemma cons_one : (Fin.cons (1 : ℤ) (fun _ => (1 : ℤ)) : Fin 4 → ℤ) = fun _ => 1 := by
  funext k; refine Fin.cases ?_ (fun i => ?_) k <;> simp

/-- **Wang Lemma 2.1**: `A₄ u = 2 u`. -/
theorem A4_u4 : (Acube 4 : Matrix (V 4) (V 4) ℤ) *ᵥ u4 = (2 : ℤ) • u4 := by
  funext z
  have h : ((Γw (Fin.cons (1 : ℤ) (fun _ => (1 : ℤ))) : Matrix (V 4) (V 4) ℤ) *ᵥ u4)
      (Fin.cons (z 0) (Fin.tail z)) = (1 + 1) * u4 (Fin.cons (z 0) (Fin.tail z)) :=
    code_eigen 1 (by norm_num) η3 (z 0) (Fin.tail z)
  rw [Fin.cons_self_tail] at h
  rw [Acube_eq_Γw, ← cons_one, h, Pi.smul_apply, smul_eq_mul]
  norm_num

/-- The pair-refinement companion `v = (Γ₀ + Γ₁ − I) u` of Lemma 2.1 is Boolean. -/
theorem u4_refined_boolean (x : V 4) :
    let v := ((Γ 0 : Matrix (V 4) (V 4) ℤ) + Γ 1) *ᵥ u4 - u4
    v x = 1 ∨ v x = -1 :=
  refined_boolean u4 u4_sign A4_u4 x

/-- **`F₄ = 8`**: the spectral bound `(4 − √4)·2²` is attained (Prop. 5.4 at `n = 4`). -/
theorem F4 : Fcube 4 = 8 := by
  apply le_antisymm
  · let b : V 4 → Bool := fun z => decide (u4 z = -1)
    have hb : toSign 4 b = u4 := by
      funext z
      simp only [toSign, b]
      rcases u4_sign z with h | h <;> simp [h]
    have h1 := Fcube_le 4 b
    have h2 := form_eq_negEdges (toSign 4 b) (toSign_sign 4 b)
    rw [hb, A4_u4, dotProduct_smul, dot_self_of_sign (sign_mul_self u4_sign), card_V,
      smul_eq_mul] at h2
    rw [hb] at h1
    push_cast at h2
    omega
  · have := Fcube_bound 4 1 (by norm_num) ⟨1, by norm_num⟩
    generalize Fcube 4 = F at this ⊢
    norm_num at this
    omega

/-- Syndrome of `x ∈ Q₇` for the parity-check matrix whose columns are `1, …, 7` in binary. -/
def syn7 (x : V 7) : ℕ :=
  (List.finRange 7).foldl (fun acc j => if x j then acc ^^^ (j.val + 1) else acc) 0

/-- Indicator of the Hamming code in `Q₇`. -/
def η7 : V 7 → ℤ := fun x => if syn7 x = 0 then 1 else 0

set_option maxRecDepth 100000 in
theorem η7_code : ∀ x : V 7, (η7 x = 1 → ∀ i, η7 (flip i x) = 0) ∧
    (η7 x = 0 → ∃ i, η7 (flip i x) = 1 ∧ ∀ j, η7 (flip j x) = 1 → j = i) := by
  decide

lemma η7_01 (x : V 7) : η7 x = 0 ∨ η7 x = 1 := by
  unfold η7; split_ifs <;> simp

/-- Wang's Boolean function on `Q₈` for the weights `(3, 1, …, 1)`. -/
def u8 : V 8 → ℤ := fun z =>
  ((Acube 7 : Matrix (V 7) (V 7) ℤ) *ᵥ η7) (Fin.tail z) + (if z 0 = true then -1 else 1) * η7 (Fin.tail z)

theorem u8_sign (z : V 8) : u8 z = 1 ∨ u8 z = -1 := by
  have h := perfect_code_boolean η7 η7_01 (fun x => (η7_code x).1) (fun x => (η7_code x).2)
    (Fin.tail z)
  simp only at h
  unfold u8
  by_cases hz : z 0 = true
  · rw [if_pos hz]
    rcases h.2 with h' | h'
    · left; linarith
    · right; linarith
  · rw [if_neg hz]
    rcases h.1 with h' | h'
    · left; linarith
    · right; linarith

/-- The weight vector `(3, 1, …, 1)` has squared norm `16`. -/
theorem w8_norm : ∑ i, (Fin.cons (3 : ℤ) (fun _ => (1 : ℤ)) : Fin 8 → ℤ) i ^ 2 = 16 := by
  rw [Fin.sum_univ_succ]; simp

/-- **Wang Lemma 3.2 (second vector)**: `Γ_{(3,1,…,1)} u = 4 u` on `Q₈`. -/
theorem Γw_u8 : (Γw (Fin.cons (3 : ℤ) (fun _ => (1 : ℤ))) : Matrix (V 8) (V 8) ℤ) *ᵥ u8 =
    (4 : ℤ) • u8 := by
  funext z
  have h : ((Γw (Fin.cons (3 : ℤ) (fun _ => (1 : ℤ))) : Matrix (V 8) (V 8) ℤ) *ᵥ u8)
      (Fin.cons (z 0) (Fin.tail z)) = (3 + 1) * u8 (Fin.cons (z 0) (Fin.tail z)) :=
    code_eigen 3 (by norm_num) η7 (z 0) (Fin.tail z)
  rw [Fin.cons_self_tail] at h
  rw [h, Pi.smul_apply, smul_eq_mul]
  norm_num

end Quadratic.Conference.Cube
