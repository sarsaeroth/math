/-
Jacobson's conjecture: statement and basic lemmas.

* `JacobsonConjecture` : for every two-sided noetherian ring `R`,
  `⨅ n, (Ring.jacobson R) ^ n = ⊥`.
* `jOmega_eq_bot_of_jacobson_mul_eq` : (left noetherian) `J * J_ω = J_ω → J_ω = ⊥`
  (noncommutative Nakayama), and the iff form.
* `jacobsonConjecture_comm` : the commutative case (Krull intersection theorem).

Notes on faithfulness.
`Ring.jacobson R : Ideal R` is the intersection of all maximal *left* ideals; this is the
(two-sided) Jacobson radical and Mathlib provides `(Ring.jacobson R).IsTwoSided`.
For `I K : Ideal R` with `R` noncommutative, `I * K = I • K` is the left ideal spanned by
products `i * k`; when `K` is two-sided this is the usual two-sided product ideal, so
`(Ring.jacobson R) ^ n` is the usual `n`-th power of the radical.
`IsNoetherianRing R` means left noetherian; `IsNoetherianRing Rᵐᵒᵖ` means right noetherian.
-/
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.Noetherian.Basic

universe u

namespace JacobsonConjecture

open Ideal

/-- **Jacobson's conjecture** (open): in a left and right noetherian ring the powers of the
Jacobson radical intersect to zero. -/
def JacobsonConjecture : Prop :=
  ∀ (R : Type u) [Ring R], IsNoetherianRing R → IsNoetherianRing Rᵐᵒᵖ →
    ⨅ n : ℕ, (Ring.jacobson R) ^ n = ⊥

/-- `J_ω := ⋂ₙ Jⁿ`. -/
abbrev jOmega (R : Type*) [Ring R] : Ideal R := ⨅ n : ℕ, (Ring.jacobson R) ^ n

/-- Noncommutative Nakayama, left version: in a left noetherian ring,
`J * J_ω = J_ω` forces `J_ω = 0`. -/
theorem jOmega_eq_bot_of_jacobson_mul_eq {R : Type*} [Ring R] [IsNoetherianRing R]
    (h : Ring.jacobson R * jOmega R = jOmega R) : jOmega R = ⊥ := by
  by_contra hne
  have hfg : (jOmega R).FG := IsNoetherian.noetherian _
  have hlt := Submodule.FG.jacobson_smul_lt hne hfg
  exact (ne_of_lt hlt) h

/-- In a left noetherian ring, `J * J_ω = J_ω ↔ J_ω = 0`; so this equation is a restatement
of Jacobson's conjecture, not a general fact. -/
theorem jacobson_mul_jOmega_eq_iff {R : Type*} [Ring R] [IsNoetherianRing R] :
    Ring.jacobson R * jOmega R = jOmega R ↔ jOmega R = ⊥ := by
  refine ⟨jOmega_eq_bot_of_jacobson_mul_eq, fun h => ?_⟩
  rw [h]
  exact Submodule.smul_bot _

/-- Sanity check: the commutative case (Krull's intersection theorem). -/
theorem jacobsonConjecture_comm (R : Type*) [CommRing R] [IsNoetherianRing R] :
    ⨅ n : ℕ, (Ring.jacobson R) ^ n = ⊥ := by
  have := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := R) (Ring.jacobson R) le_rfl
  simpa [smul_eq_mul, Ideal.mul_top] using this

end JacobsonConjecture
