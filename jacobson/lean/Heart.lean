/-
Copyright: see repository README.

# The heart of a subdirectly irreducible ring

For a two-sided ideal `H ≠ 0` contained in every nonzero two-sided ideal (the *heart*; in the
minimal counterexample `H = J_ω`):
* `lann_heart_prime`: the left annihilator `P = {x | x H = 0}` is a prime ideal in the
  noncommutative (ideal-wise) sense: `A B ⊆ P ⇒ A ⊆ P ∨ B ⊆ P` for two-sided `A, B`
  (paper Prop. `prop:min` (c)).
* `heart_le_jOmega`, `jOmega_ne_bot_of_heart`: if no power of `J` vanishes, then `H ⊆ J_ω`, so
  the ring fails JC. This is the abstract core of the localization result
  (paper Thm `thm:locinherit`): a subdirectly irreducible ring fails JC exactly when its radical
  is not nilpotent.
-/
import Symmetry

namespace JacobsonConjecture

open Ideal

variable {R : Type*} [Ring R] (H : Ideal R) [H.IsTwoSided]

/-- The left annihilator of a two-sided ideal, as a two-sided ideal. -/
def lann : Ideal R where
  carrier := {x | ∀ h ∈ H, x * h = 0}
  add_mem' := by
    intro a b ha hb h hh
    simp only [Set.mem_ofPred_eq] at ha hb
    rw [add_mul, ha h hh, hb h hh, add_zero]
  zero_mem' := by intro h _; simp
  smul_mem' := by
    intro c x hx h hh
    simp only [Set.mem_ofPred_eq] at hx
    rw [smul_eq_mul, mul_assoc, hx h hh, mul_zero]

omit [H.IsTwoSided] in
lemma mem_lann {x : R} : x ∈ lann H ↔ ∀ h ∈ H, x * h = 0 := Iff.rfl

instance : (lann H).IsTwoSided :=
  ⟨fun b ha h hh => by
    rw [mul_assoc]
    exact ha _ (H.mul_mem_left b hh)⟩

/-- **The left annihilator of the heart is prime** (ideal-wise). -/
theorem lann_heart_prime (hmin : ∀ A : Ideal R, A.IsTwoSided → A ≠ ⊥ → H ≤ A)
    (A B : Ideal R) [A.IsTwoSided] [B.IsTwoSided] (hAB : A * B ≤ lann H) :
    A ≤ lann H ∨ B ≤ lann H := by
  by_cases hB : B * H = ⊥
  · right
    intro b hb h hh
    have : b * h ∈ B * H := Ideal.mul_mem_mul hb hh
    rwa [hB, Submodule.mem_bot] at this
  · left
    have hle : H ≤ B * H := hmin _ inferInstance hB
    intro a ha h hh
    -- `a * h ∈ A * (B * H)`, and every element of `A * B * H` is killed: `(A B) H = 0`.
    have h1 : a * h ∈ A * (B * H) := Ideal.mul_mem_mul ha (hle hh)
    have h2 : A * (B * H) ≤ ⊥ := by
      refine Submodule.mul_le.2 fun x hx w hw => ?_
      rw [Submodule.mem_bot]
      refine Submodule.mul_induction_on hw ?_ ?_
      · intro b hb y hy
        rw [← mul_assoc]
        exact hAB (Ideal.mul_mem_mul hx hb) y hy
      · intro p q hp hq
        rw [mul_add, hp, hq, add_zero]
    have := h2 h1
    rwa [Submodule.mem_bot] at this

omit [H.IsTwoSided] in
/-- If `H` lies in every nonzero two-sided ideal and no power of `J` is zero, then
`H ⊆ J_ω`. -/
theorem heart_le_jOmega (hmin : ∀ A : Ideal R, A.IsTwoSided → A ≠ ⊥ → H ≤ A)
    (hnil : ∀ n : ℕ, (Ring.jacobson R) ^ n ≠ ⊥) : H ≤ jOmega R :=
  le_iInf fun n => hmin _ inferInstance (hnil n)

omit [H.IsTwoSided] in
/-- **Subdirectly irreducible rings fail JC iff the radical is not nilpotent** (abstract core
of paper Thm `thm:locinherit`). -/
theorem jOmega_ne_bot_iff_of_heart (hH : H ≠ ⊥)
    (hmin : ∀ A : Ideal R, A.IsTwoSided → A ≠ ⊥ → H ≤ A) :
    jOmega R ≠ ⊥ ↔ ∀ n : ℕ, (Ring.jacobson R) ^ n ≠ ⊥ := by
  constructor
  · intro h n hn
    apply h
    rw [eq_bot_iff]
    exact le_trans (iInf_le _ n) hn.le
  · intro hnil h
    apply hH
    rw [eq_bot_iff]
    exact le_trans (heart_le_jOmega H hmin hnil) h.le

end JacobsonConjecture
