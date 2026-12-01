/-
Copyright: see repository README.

# The semiprime Krull-dimension induction (paper §`sec:kdim2`)

* `JCBelow d`: JC holds for all two-sided noetherian rings (in the universe of `R`) of right
  Krull dimension `< d`.
* `jOmega_eq_bot_of_mem_jOmega_of_rann` (**Lemma `lem:noreg`**): if `R` is two-sided noetherian,
  `rK R ≤ d`, JC holds below `d`, and `J_ω` contains `c` with `r.ann(c) = 0`, then `J_ω = 0`.
  (The paper phrases this as "`J_ω` contains no such `c`" for `d ≥ 1`; in a nonzero ring
  `J_ω = 0` contradicts `r.ann(c) = 0`, see `not_mem_jOmega_of_rann`.) The factor-ring clause of
  the lemma is the same statement applied to `R ⧸ A`, with `rK (R ⧸ A) ≤ rK R`
  (`rK_quotient_ring_le`) and the image of `J_ω` in `J_ω(R ⧸ A)` (`map_mem_jOmega`).
* `jOmega_eq_bot_of_isSemiprimeRing` (**Theorem `thm:semiprime`**): if `R` is semiprime and
  two-sided noetherian with `rK R ≤ d`, and JC holds for noetherian rings of right Krull
  dimension `< d`, then `J_ω(R) = 0`. The proof is the paper's: `A = r.ann(J_ω)`, `R' = R ⧸ A` is
  semiprime, the image of `J_ω` has zero right annihilator in `R'`, Goldie gives a regular element
  in `J_ω(R')`, and Lemma `lem:noreg` applies to `R'`.
* `jOmega_eq_bot_of_isSemiprimeRing_of_rK_le_two`: the clause "with (L), every semiprime
  noetherian ring of right Krull dimension `≤ 2` satisfies JC", with (L) (JC for `rK ≤ 1`, i.e.
  `rK < 2`) as the hypothesis `JCBelow 2`.
-/
import KdimTools
import Goldie
import Symmetry

universe u

namespace JacobsonConjecture

open Deviation Submodule Function MulOpposite Ideal

/-- **JC below `d`**: every two-sided noetherian ring `T` (in universe `u`) with `rK T < d`
satisfies `J_ω(T) = 0`. -/
def JCBelow (d : WithTop (WithBot Ordinal.{u})) : Prop :=
  ∀ (T : Type u) [Ring T], IsNoetherianRing T → IsNoetherianRing Tᵐᵒᵖ → rK T < d →
    jOmega T = ⊥

variable {R : Type u} [Ring R]

theorem isNoetherianRing_quotient_of (I : Ideal R) [I.IsTwoSided] [IsNoetherianRing R] :
    IsNoetherianRing (R ⧸ I) :=
  isNoetherianRing_of_surjective R (R ⧸ I) (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

theorem isNoetherianRing_quotient_op_of (I : Ideal R) [I.IsTwoSided] [IsNoetherianRing Rᵐᵒᵖ] :
    IsNoetherianRing (R ⧸ I)ᵐᵒᵖ := by
  refine isNoetherianRing_of_surjective Rᵐᵒᵖ (R ⧸ I)ᵐᵒᵖ (RingHom.op (Ideal.Quotient.mk I)) ?_
  intro y
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective y.unop
  exact ⟨op x, unop_injective hx⟩

/-- **Lemma `lem:noreg`.** Let `R` be two-sided noetherian with `rK R ≤ d`, and assume JC for
noetherian rings of right Krull dimension `< d`. If `J_ω` contains an element `c` with
`r.ann(c) = 0`, then `J_ω = 0`. -/
theorem jOmega_eq_bot_of_mem_jOmega_of_rann [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    {d : WithTop (WithBot Ordinal.{u})} (hd : rK R ≤ d) (hJC : JCBelow d) {c : R}
    (hcX : c ∈ jOmega R) (hc : ∀ x : R, c * x = 0 → x = 0) : jOmega R = ⊥ := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  -- `c² ∈ J_ω J` and `r.ann(c²) = 0`
  have hc2 : ∀ x : R, c * c * x = 0 → x = 0 := fun x hx =>
    hc x (hc _ (by rw [← mul_assoc]; exact hx))
  let K : Ideal R := jOmega R * Ring.jacobson R
  have hc2K : c * c ∈ K := Ideal.mul_mem_mul hcX (jOmega_le_jacobson R hcX)
  let T := R ⧸ K
  have : IsNoetherianRing T := isNoetherianRing_quotient_of K
  have : IsNoetherianRing Tᵐᵒᵖ := isNoetherianRing_quotient_op_of K
  -- `rK T < d`
  have hT : rK T < d := by
    rw [rK_quotient_ring]
    have hle : kdim Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ opIdeal K) ≤ kdim Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Rᵐᵒᵖ ∙ op (c * c)) := by
      rw [kdim_quotient, kdim_quotient]
      refine dev_mono_interval ?_ le_top le_rfl
      rw [Submodule.span_singleton_le_iff_mem, mem_opIdeal, unop_op]
      exact hc2K
    exact lt_of_lt_of_le (lt_of_le_of_lt hle (rK_quotient_span_lt (c * c) hc2)) hd
  have hJT : jOmega T = ⊥ := hJC T inferInstance inferInstance hT
  -- `J_ω ⊆ J_ω J`, so `J_ω = 0` by Nakayama
  have hle : jOmega R ≤ K := by
    intro x hx
    have := map_mem_jOmega (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective hx
    rw [hJT, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  exact eq_bot_of_le_mul_jacobson _ hle

/-- In a nonzero ring the hypotheses of `lem:noreg` are contradictory: under the hypotheses of
`jOmega_eq_bot_of_mem_jOmega_of_rann`, `J_ω` contains no `c` with `r.ann(c) = 0`. -/
theorem not_mem_jOmega_of_rann [Nontrivial R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    {d : WithTop (WithBot Ordinal.{u})} (hd : rK R ≤ d) (hJC : JCBelow d) {c : R}
    (hcX : c ∈ jOmega R) (hc : ∀ x : R, c * x = 0 → x = 0) : False := by
  have h := jOmega_eq_bot_of_mem_jOmega_of_rann hd hJC hcX hc
  rw [h, Submodule.mem_bot] at hcX
  subst hcX
  exact one_ne_zero (hc 1 (zero_mul 1))

/-- **Theorem `thm:semiprime`.** Let `R` be semiprime and noetherian on both sides with
`rK R ≤ d`, and assume JC for noetherian rings of right Krull dimension `< d`. Then `R`
satisfies JC. -/
theorem jOmega_eq_bot_of_isSemiprimeRing [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hR : IsSemiprimeRing R) {d : WithTop (WithBot Ordinal.{u})} (hd : rK R ≤ d)
    (hJC : JCBelow d) : jOmega R = ⊥ := by
  have hsp := isSemiprimeRing_iff.mp hR
  let I : Ideal R := jOmega R
  let A : Ideal R := rann I
  -- `A ∩ I = 0`
  have hAI : ∀ x, x ∈ I → x ∈ A → x = 0 := fun x hxI hxA =>
    hsp x fun r => by rw [mul_assoc]; exact mem_rann.mp (A.mul_mem_left r hxA) x hxI
  -- `I r ⊆ A ⇒ r ∈ A`
  have hIA : ∀ r : R, (∀ i ∈ I, i * r ∈ A) → r ∈ A := fun r h =>
    mem_rann.mpr fun i hi => hAI _ (IsTwoSided.mul_mem_of_left r hi) (h i hi)
  let R' := R ⧸ A
  let f : R →+* R' := Ideal.Quotient.mk A
  have : IsNoetherianRing R' := isNoetherianRing_quotient_of A
  have : IsNoetherianRing R'ᵐᵒᵖ := isNoetherianRing_quotient_op_of A
  -- `R'` is semiprime
  have hR' : IsSemiprimeRing R' := by
    rw [isSemiprimeRing_iff]
    intro a' ha'
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine mem_rann.mpr fun x hx => hsp _ fun s => ?_
    have h1 := ha' (f (s * x))
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h1
    have h2 := mem_rann.mp h1 x hx
    calc x * a * s * (x * a) = x * (a * (s * x) * a) := by noncomm_ring
      _ = 0 := h2
  -- `J_ω(R')` has zero right annihilator
  have hrann : rann (jOmega R') = ⊥ := by
    rw [eq_bot_iff]
    intro r' hr'
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
    rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    refine hIA r fun i hi => ?_
    have h1 := mem_rann.mp hr' (f i) (map_mem_jOmega f Ideal.Quotient.mk_surjective hi)
    rwa [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h1
  -- Goldie: a regular element in `J_ω(R')`
  obtain ⟨c', hc'J, hc'reg⟩ := hR'.exists_mem_nonZeroDivisors_of_rann_eq_bot hrann
  have hc' : ∀ x : R', c' * x = 0 → x = 0 := fun x hx =>
    (mem_nonZeroDivisors_iff.mp hc'reg).1 x hx
  -- Lemma `lem:noreg` for `R'`
  have hd' : rK R' ≤ d := (rK_quotient_ring_le A).trans hd
  have hJ' : jOmega R' = ⊥ := jOmega_eq_bot_of_mem_jOmega_of_rann hd' hJC hc'J hc'
  -- hence `I ⊆ A ∩ I = 0`
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have h1 := map_mem_jOmega f Ideal.Quotient.mk_surjective hx
  rw [hJ', Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at h1
  exact hAI x hx h1

/-- The clause of **Theorem `thm:semiprime`** with Lenagan's theorem (L): (L) says JC holds for
noetherian rings of right Krull dimension `≤ 1`, i.e. `JCBelow 2`; then every semiprime
noetherian ring of right Krull dimension `≤ 2` satisfies JC. -/
theorem jOmega_eq_bot_of_isSemiprimeRing_of_rK_le_two [IsNoetherianRing R]
    [IsNoetherianRing Rᵐᵒᵖ] (hR : IsSemiprimeRing R) (hL : JCBelow.{u} 2) (hd : rK R ≤ 2) :
    jOmega R = ⊥ :=
  jOmega_eq_bot_of_isSemiprimeRing hR hd hL

end JacobsonConjecture
