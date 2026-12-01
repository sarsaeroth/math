import Mathlib
import ConfCube

/-!
# Wang's weighted-cube refinements: the exact algebra of Lemma 2.1 and Lemma 3.2

Source: Wang, arXiv 2611.14906, §2 (Lemma 2.1) and §3.1 (Lemma 3.2).  Notes: `work/lean_conf/notes.md`.

* `pair_refinement` : abstract form of the pair refinement.  If `L² = R² = 2I`, `RL = −LR` and
  `(L + R)u = 2u`, then with `v = (L − I)u`:
  `Lu = u + v`, `Ru = u − v`, `Lv = u − v`, `Rv = −u − v`, and for `Γ' = ((a+b)/2) L + ((a−b)/2) R`
  (written doubled, `2Γ' = (a+b)L + (a−b)R`): `2Γ'u = 2(au + bv)`, `2Γ'v = 2(bu − av)`.
* `pair_sq`, `pair_anticomm` : `L = Γ_i + Γ_j`, `R = Γ_k + Γ_l` (distinct directions) satisfy the
  hypotheses (Clifford relations).
* `four_signs` : four signs summing to `2` have `e₀ + e₁ − 1 = ±1`.
* `refined_boolean` : for Boolean `u` on `Q₄` with `A₄ u = 2u`, `v = (Γ₀ + Γ₁ − I)u` is Boolean.
* `perfect_code_boolean` : if `η` is the indicator of a perfect code (no two adjacent, every other
  vertex has exactly one neighbour in it), then `g ± η` are Boolean, `g = A_d η`.
* `Γw_cons_mulVec`, `code_eigen` : with weights `(c, 1, …, 1)` on `Q_{d+1}` and `d = 2c + 1`, the
  function `u = (g + η, g − η)` satisfies `Γ_w u = (c + 1) u`  (Lemma 2.1 with `c = 1, d = 3`;
  Lemma 3.2 second vector with `c = 3, d = 7`).
-/

open Matrix Finset

namespace Quadratic.Conference.Cube

section Abstract

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- **Pair refinement, operator algebra** (Wang Lemma 2.1, second replacement). -/
theorem pair_refinement (L Rm : Matrix ι ι R) (hL : L * L = (2 : R) • 1) (hR : Rm * Rm = (2 : R) • 1)
    (hLR : Rm * L = -(L * Rm)) (u : ι → R) (hu : (L + Rm) *ᵥ u = (2 : R) • u) (a b : R) :
    let v := L *ᵥ u - u
    L *ᵥ u = u + v ∧ Rm *ᵥ u = u - v ∧ L *ᵥ v = u - v ∧ Rm *ᵥ v = -u - v ∧
      ((a + b) • L + (a - b) • Rm) *ᵥ u = (2 : R) • (a • u + b • v) ∧
      ((a + b) • L + (a - b) • Rm) *ᵥ v = (2 : R) • (b • u - a • v) := by
  intro v
  have hsum : L *ᵥ u + Rm *ᵥ u = (2 : R) • u := by rw [← add_mulVec, hu]
  have hRu : Rm *ᵥ u = u - v := by
    funext i; have := congrFun hsum i
    simp only [v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination this
  have hLLu : L *ᵥ (L *ᵥ u) = (2 : R) • u := by rw [mulVec_mulVec, hL, smul_mulVec, one_mulVec]
  have hLv : L *ᵥ v = u - v := by
    simp only [v]
    rw [mulVec_sub, hLLu]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hRLu : Rm *ᵥ (L *ᵥ u) = -(L *ᵥ (Rm *ᵥ u)) := by
    rw [mulVec_mulVec, hLR, neg_mulVec, ← mulVec_mulVec]
  have hRv : Rm *ᵥ v = -u - v := by
    have e : Rm *ᵥ v = Rm *ᵥ (L *ᵥ u) - Rm *ᵥ u := by simp only [v]; rw [mulVec_sub]
    rw [e, hRLu, hRu, mulVec_sub, hLv]
    funext i
    simp only [v, Pi.sub_apply, Pi.neg_apply]
    ring
  have hLu : L *ᵥ u = u + v := by simp only [v]; abel
  refine ⟨hLu, hRu, hLv, hRv, ?_, ?_⟩
  · rw [add_mulVec, smul_mulVec, smul_mulVec, hLu, hRu]
    funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rw [add_mulVec, smul_mulVec, smul_mulVec, hLv, hRv]
    funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

end Abstract

variable {d : ℕ} {R : Type*} [CommRing R]

theorem pair_sq {i j : Fin d} (hij : i ≠ j) :
    ((Γ i : Matrix (V d) (V d) R) + Γ j) * (Γ i + Γ j) = (2 : R) • 1 := by
  rw [add_mul, mul_add, mul_add, Γ_sq, Γ_sq, Γ_anticomm hij, two_smul]
  abel

theorem pair_anticomm {i j k l : Fin d} (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    ((Γ k : Matrix (V d) (V d) R) + Γ l) * (Γ i + Γ j) = -((Γ i + Γ j) * (Γ k + Γ l)) := by
  rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, Γ_anticomm hik.symm,
    Γ_anticomm hjk.symm, Γ_anticomm hil.symm, Γ_anticomm hjl.symm]
  abel

/-- Four signs with sum `2`: exactly one is negative, so `e₀ + e₁ − 1 = ±1`. -/
theorem four_signs (e₀ e₁ e₂ e₃ : ℤ) (h₀ : e₀ = 1 ∨ e₀ = -1) (h₁ : e₁ = 1 ∨ e₁ = -1)
    (h₂ : e₂ = 1 ∨ e₂ = -1) (h₃ : e₃ = 1 ∨ e₃ = -1) (hs : e₀ + e₁ + e₂ + e₃ = 2) :
    e₀ + e₁ - 1 = 1 ∨ e₀ + e₁ - 1 = -1 := by
  omega

/-- **Wang Lemma 2.1**: for a Boolean `u` on `Q₄` with `A₄ u = 2u`, `v = (Γ₀ + Γ₁ − I) u` is Boolean. -/
theorem refined_boolean (u : V 4 → ℤ) (hu : ∀ x, u x = 1 ∨ u x = -1)
    (hA : (Acube 4 : Matrix (V 4) (V 4) ℤ) *ᵥ u = (2 : ℤ) • u) (x : V 4) :
    let v := ((Γ 0 : Matrix (V 4) (V 4) ℤ) + Γ 1) *ᵥ u - u
    v x = 1 ∨ v x = -1 := by
  intro v
  have huu := sign_mul_self hu
  have hsgn : ∀ i : Fin 4, u x * ((Γ i : Matrix (V 4) (V 4) ℤ) *ᵥ u) x = 1 ∨
      u x * ((Γ i : Matrix (V 4) (V 4) ℤ) *ᵥ u) x = -1 := fun i => by
    rw [Γ_mulVec]
    rcases hu x with h1 | h1 <;> rcases sgn_int i x with h2 | h2 <;> rcases hu (flip i x) with h3 | h3 <;>
      simp [h1, h2, h3]
  have hsum : ∑ i : Fin 4, u x * ((Γ i : Matrix (V 4) (V 4) ℤ) *ᵥ u) x = 2 := by
    rw [← mul_sum]
    have : ∑ i : Fin 4, ((Γ i : Matrix (V 4) (V 4) ℤ) *ᵥ u) x = (Acube 4 *ᵥ u) x := by
      rw [Acube, sum_mulVec, Finset.sum_apply]
    rw [this, hA, Pi.smul_apply, smul_eq_mul]
    linear_combination 2 * huu x
  rw [Fin.sum_univ_four] at hsum
  have h := four_signs _ _ _ _ (hsgn 0) (hsgn 1) (hsgn 2) (hsgn 3) hsum
  have hv : u x * v x = u x * ((Γ 0 : Matrix (V 4) (V 4) ℤ) *ᵥ u) x +
      u x * ((Γ 1 : Matrix (V 4) (V 4) ℤ) *ᵥ u) x - 1 := by
    simp only [v, Pi.sub_apply, add_mulVec, Pi.add_apply]
    linear_combination -(huu x)
  rw [← hv] at h
  rcases hu x with h1 | h1 <;> rw [h1] at h <;> omega

/-- **Perfect codes give Boolean functions** (Wang Lemma 2.1 with `{000,111}`, Lemma 3.2 with the
Hamming code): if `η` is the indicator of a set with no two adjacent vertices such that every
vertex outside has exactly one neighbour inside, then `g = A_d η` has `g ± η` Boolean. -/
theorem perfect_code_boolean (η : V d → ℤ) (h01 : ∀ x, η x = 0 ∨ η x = 1)
    (hin : ∀ x, η x = 1 → ∀ i, η (flip i x) = 0)
    (hout : ∀ x, η x = 0 → ∃ i, η (flip i x) = 1 ∧ ∀ j, η (flip j x) = 1 → j = i) (x : V d) :
    let g := (Acube d : Matrix (V d) (V d) ℤ) *ᵥ η
    (g x + η x = 1 ∨ g x + η x = -1) ∧ (g x - η x = 1 ∨ g x - η x = -1) := by
  intro g
  have hg : g x = ∑ i, sgn i x * η (flip i x) := Acube_mulVec η x
  rcases h01 x with h | h
  · obtain ⟨i, hi, huniq⟩ := hout x h
    have : g x = sgn i x := by
      rw [hg, sum_eq_single i]
      · rw [hi, mul_one]
      · intro j _ hj
        rcases h01 (flip j x) with h' | h'
        · rw [h', mul_zero]
        · exact absurd (huniq j h') hj
      · simp
    rw [this, h]
    rcases sgn_int i x with h2 | h2 <;> simp [h2]
  · have : g x = 0 := by rw [hg]; exact sum_eq_zero fun i _ => by rw [hin x h i, mul_zero]
    rw [this, h]; norm_num

/-- Weights `(c, 1, …, 1)`: the block action of `Γ_w` on `Q_{d+1}` (first bit = the weight-`c`
coordinate). -/
theorem Γw_cons_mulVec (c : R) (f : V (d + 1) → R) (b : Bool) (y : V d) :
    ((Γw (Fin.cons c (fun _ => (1 : R)) : Fin (d + 1) → R)) *ᵥ f) (Fin.cons b y) =
      c * f (Fin.cons (!b) y) +
        (if b = true then -1 else 1) * ∑ i, sgn i y * f (Fin.cons b (flip i y)) := by
  rw [Γw, Fin.sum_univ_succ, add_mulVec, sum_mulVec]
  simp only [Pi.add_apply, Finset.sum_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul, Γ_mulVec,
    Fin.cons_zero, Fin.cons_succ, sgn_zero, flip_zero_cons, flip_succ_cons, sgn_succ_cons, one_mul,
    mul_one, mul_sum, mul_assoc]
  try (congr 1; exact sum_congr rfl fun i _ => by ring)

/-- **The code eigenfunction** (Wang Lemma 2.1 for `c = 1`, `d = 3`; Lemma 3.2 for `c = 3`, `d = 7`):
if `A_d² = (2c+1) I` (i.e. `d = 2c + 1`) and `g = A_d η`, then `u = (g + η, g − η)` satisfies
`Γ_{(c,1,…,1)} u = (c + 1) u`. -/
theorem code_eigen (c : R) (hd : (d : R) = 2 * c + 1) (η : V d → R) (b : Bool) (y : V d) :
    let g := (Acube d : Matrix (V d) (V d) R) *ᵥ η
    let u : V (d + 1) → R := fun z => g (Fin.tail z) + (if z 0 = true then -1 else 1) * η (Fin.tail z)
    ((Γw (Fin.cons c (fun _ => (1 : R)) : Fin (d + 1) → R)) *ᵥ u) (Fin.cons b y) =
      (c + 1) * u (Fin.cons b y) := by
  intro g u
  rw [Γw_cons_mulVec]
  have hAg : (Acube d : Matrix (V d) (V d) R) *ᵥ g = (2 * c + 1) • η := by
    simp only [g]; rw [mulVec_mulVec, Acube_sq, smul_mulVec, one_mulVec, hd]
  have hAgy := congrFun hAg y
  have hgy : g y = ∑ i, sgn i y * η (flip i y) := Acube_mulVec η y
  rw [Acube_mulVec] at hAgy
  simp only [Pi.smul_apply, smul_eq_mul] at hAgy
  simp only [u, Fin.tail_cons, Fin.cons_zero, mul_add, sum_add_distrib, ← hgy]
  have e : ∑ i, sgn i y * ((if b = true then -1 else 1) * η (flip i y)) =
      (if b = true then -1 else 1) * g y := by
    rw [hgy, mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [e, hAgy]
  cases b <;> simp <;> ring

end Quadratic.Conference.Cube
