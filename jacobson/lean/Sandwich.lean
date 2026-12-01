/-
Copyright: see repository README.

# Sandwich transfer of the Artin–Rees property (paper Thm `thm:sandwich`, left mirror)

Let `I` be a subring of `S` with `J(S) ⊆ I` and `J(I)ᵐ ⊆ J(S)`. If `J(S)` has the (left)
Artin–Rees property for left ideals of `S`, then `J(I)` has it for left ideals of `I`.
Along the way: `J(S) ⊆ I` forces `J(S) ⊆ J(I)` (`mem_jacobson_subring`).

Mathlib's `Ideal A` is a left ideal; the paper states the right-handed version, which is this
theorem applied to opposite rings.
-/
import Symmetry

namespace JacobsonConjecture

open Ideal

/-- The left Artin–Rees property of an ideal `Jd` of `A`: every left ideal `K` has some `n`
with `K ∩ Jdⁿ ⊆ Jd K`. -/
def LeftAR (A : Type*) [Ring A] (Jd : Ideal A) : Prop :=
  ∀ K : Ideal A, ∃ n : ℕ, K ⊓ Jd ^ n ≤ Jd * K

variable {S : Type*} [Ring S] (I : Subring S)

/-- If `J(S) ⊆ I`, every element of `J(S)` is in `J(I)`. -/
theorem mem_jacobson_subring (hJ : ∀ x ∈ Ring.jacobson S, x ∈ I) {x : I}
    (hx : (x : S) ∈ Ring.jacobson S) : x ∈ Ring.jacobson I := by
  apply mem_jacobson_of_forall_left_inv
  intro y
  obtain ⟨v, -, hv1⟩ := exists_inv_mul_add_one (op_mem_jacobson hx) (MulOpposite.op (y : S))
  -- `v.unop` is a left inverse of `x * y + 1` in `S`
  have hv : v.unop * ((x : S) * y + 1) = 1 := by
    have := congrArg MulOpposite.unop hv1
    simpa [MulOpposite.unop_mul, MulOpposite.unop_add] using this
  -- and it lies in `I`: `v = 1 - v x y` with `v x y ∈ J(S) ⊆ I`
  have hvxy : v.unop * (x : S) * y ∈ Ring.jacobson S :=
    (Ring.jacobson S).mul_mem_right _ ((Ring.jacobson S).mul_mem_left _ hx)
  have hveq : v.unop = 1 - v.unop * (x : S) * y := by
    have : v.unop * (x : S) * y + v.unop = 1 := by rw [← hv]; noncomm_ring
    rw [← this]; abel
  have hvI : v.unop ∈ I := by
    rw [hveq]; exact I.sub_mem I.one_mem (hJ _ hvxy)
  refine ⟨⟨v.unop, hvI⟩, ?_⟩
  apply Subtype.ext
  simpa using hv

variable {I}

lemma coe_mem_jacobson_pow (m : ℕ) (hm : ∀ x ∈ (Ring.jacobson I) ^ m, (x : S) ∈ Ring.jacobson S)
    (n : ℕ) : ∀ x ∈ (Ring.jacobson I) ^ (m * n), (x : S) ∈ (Ring.jacobson S) ^ n := by
  induction n with
  | zero => intro x _; simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ n ih =>
    intro x hx
    rw [Nat.mul_succ, Ideal.IsTwoSided.pow_add] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [Subring.coe_mul, Submodule.pow_succ]
      exact Ideal.mul_mem_mul (ih a ha) (hm b hb)
    · intro a b ha hb
      rw [Subring.coe_add]
      exact add_mem ha hb

/-- **Sandwich transfer** (left mirror of paper Thm `thm:sandwich`). -/
theorem leftAR_subring (hJ : ∀ x ∈ Ring.jacobson S, x ∈ I) (m : ℕ)
    (hm : ∀ x ∈ (Ring.jacobson I) ^ m, (x : S) ∈ Ring.jacobson S)
    (hAR : LeftAR S (Ring.jacobson S)) : LeftAR I (Ring.jacobson I) := by
  intro K
  set K' : Ideal S := Ideal.span ((fun x : I => (x : S)) '' (K : Set I))
  obtain ⟨n, hn⟩ := hAR K'
  refine ⟨m * n, ?_⟩
  -- `P s`: `s` is the image of an element of `J(I) K`
  let P : S → Prop := fun s => ∃ z ∈ Ring.jacobson I * K, (z : S) = s
  have hP0 : P 0 := ⟨0, zero_mem _, rfl⟩
  have hPadd : ∀ a b, P a → P b → P (a + b) := by
    rintro a b ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨z + w, add_mem hz hw, rfl⟩
  have hjk : ∀ k' ∈ K', ∀ j ∈ Ring.jacobson S, P (j * k') := by
    intro k' hk'
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hk'
    · rintro _ ⟨k, hk, rfl⟩ j hj
      exact ⟨⟨j, hJ j hj⟩ * k,
        Ideal.mul_mem_mul (mem_jacobson_subring I hJ (by simpa using hj)) hk, rfl⟩
    · intro j _
      simpa using hP0
    · intro a b _ _ ha hb j hj
      rw [mul_add]
      exact hPadd _ _ (ha j hj) (hb j hj)
    · intro s a _ ha j hj
      rw [smul_eq_mul, ← mul_assoc]
      exact ha _ ((Ring.jacobson S).mul_mem_right s hj)
  have hprod : ∀ y ∈ Ring.jacobson S * K', P y := by
    intro y hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro j hj k' hk'
      exact hjk k' hk' j hj
    · intro a b ha hb
      exact hPadd _ _ ha hb
  rintro x ⟨hxK, hxJ⟩
  have h1 : (x : S) ∈ K' := Ideal.subset_span ⟨x, hxK, rfl⟩
  have h2 : (x : S) ∈ (Ring.jacobson S) ^ n := coe_mem_jacobson_pow m hm n x hxJ
  obtain ⟨z, hz, hzx⟩ := hprod _ (hn ⟨h1, h2⟩)
  have : z = x := Subtype.ext hzx
  rwa [← this]

end JacobsonConjecture
