/-
Jacobson's conjecture: core reductions (notes 01, 02, 04 of ~/math/jacobson/directions).

* `op_mem_jacobson` : `x ∈ J(R) → op x ∈ J(Rᵐᵒᵖ)` (left/right symmetry of the radical, one
  inclusion, via the unit characterisation).
* `eq_bot_of_le_mul_jacobson` : right-sided Nakayama for two-sided ideals in a right
  noetherian ring: `H ≤ H * J → H = 0`.
* `exists_minimal_counterexample` (note 01 Prop 1) : if `R` is two-sided noetherian with
  `J_ω ≠ 0`, some quotient `R ⧸ I` is two-sided noetherian, has `J_ω ≠ 0` contained in every
  nonzero two-sided ideal, and `J * J_ω = J_ω * J = J_ω * J_ω = 0`.
* `jOmega_eq_bot_of_annihilator_transfer` (note 02 Thm 2.1, left-module mirror) : if `R` is
  left noetherian, `I * Jᵏ = 0`, and `R ⧸ I` satisfies module JC for f.g. left modules, then
  `J_ω = 0`.
* `minimal_counterexample_bimodule_witness` (note 04 Thm 4.1, minimal-counterexample
  direction) : in the minimal counterexample, `M := J` is killed by `J_ω` on both sides,
  is f.g. on both sides, and `⋂ₙ M * Jⁿ ⊇ J_ω ≠ 0`.
-/
import Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Tactic.NoncommRing

universe u

namespace JacobsonConjecture

open Ideal

section Opposite

variable {R : Type*} [Ring R]

lemma mul_add_one_eq_one_of_mem_bot {z y x : R}
    (h : z * y * x + z - 1 ∈ (⊥ : Ideal R)) : z * (y * x + 1) = 1 := by
  rw [Submodule.mem_bot, sub_eq_zero] at h
  rw [mul_add, mul_one, ← mul_assoc]
  exact h

/-- For `x ∈ J(R)` and any `y`, the element `y * x + 1` has a two-sided inverse. -/
lemma exists_inv_mul_add_one {x : R} (hx : x ∈ Ring.jacobson R) (y : R) :
    ∃ v : R, v * (y * x + 1) = 1 ∧ (y * x + 1) * v = 1 := by
  rw [← Ideal.jacobson_bot] at hx
  obtain ⟨z, hz⟩ := Ideal.mem_jacobson_iff.1 hx y
  have hz' : z * (y * x + 1) = 1 := mul_add_one_eq_one_of_mem_bot hz
  obtain ⟨w, hw⟩ := Ideal.mem_jacobson_iff.1 hx (-(z * y))
  have hw' : w * (-(z * y) * x + 1) = 1 := mul_add_one_eq_one_of_mem_bot hw
  have hzeq : -(z * y) * x + 1 = z := by
    have h1 : z * y * x + z = 1 := by
      rw [mul_add, mul_one, ← mul_assoc] at hz'
      exact hz'
    calc -(z * y) * x + 1 = 1 - z * y * x := by rw [neg_mul]; abel
      _ = z := (eq_sub_of_add_eq' h1).symm
  rw [hzeq] at hw'
  have hwv : w = y * x + 1 := by
    calc w = w * (z * (y * x + 1)) := by rw [hz', mul_one]
      _ = (w * z) * (y * x + 1) := by rw [mul_assoc]
      _ = y * x + 1 := by rw [hw', one_mul]
  refine ⟨z, hz', ?_⟩
  rw [← hwv]
  exact hw'

/-- One inclusion of the left/right symmetry of the Jacobson radical. -/
theorem op_mem_jacobson {x : R} (hx : x ∈ Ring.jacobson R) :
    MulOpposite.op x ∈ Ring.jacobson Rᵐᵒᵖ := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  obtain ⟨v, -, hv2⟩ := exists_inv_mul_add_one hx y.unop
  refine ⟨MulOpposite.op (1 - x * v * y.unop), ?_⟩
  rw [Submodule.mem_bot]
  apply MulOpposite.unop_injective
  simp only [MulOpposite.unop_sub, MulOpposite.unop_add, MulOpposite.unop_mul,
    MulOpposite.unop_op, MulOpposite.unop_one, MulOpposite.unop_zero]
  calc x * (y.unop * (1 - x * v * y.unop)) + (1 - x * v * y.unop) - 1
        = x * y.unop - x * ((y.unop * x + 1) * v) * y.unop := by noncomm_ring
    _ = x * y.unop - x * 1 * y.unop := by rw [hv2]
    _ = 0 := by noncomm_ring

/-- A two-sided ideal of `R`, viewed as a left ideal of `Rᵐᵒᵖ` (i.e. as a right ideal). -/
def opIdeal (H : Ideal R) [H.IsTwoSided] : Ideal Rᵐᵒᵖ where
  carrier := {x | x.unop ∈ H}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, MulOpposite.unop_add] at ha hb ⊢
    exact H.add_mem ha hb
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq, smul_eq_mul, MulOpposite.unop_mul] at hx ⊢
    exact Ideal.mul_mem_right _ H hx

lemma mem_opIdeal {H : Ideal R} [H.IsTwoSided] {x : Rᵐᵒᵖ} : x ∈ opIdeal H ↔ x.unop ∈ H :=
  Iff.rfl

/-- **Right-sided Nakayama** for a two-sided ideal of a right noetherian ring:
`H ≤ H * J(R)` forces `H = 0`. -/
theorem eq_bot_of_le_mul_jacobson [IsNoetherianRing Rᵐᵒᵖ] (H : Ideal R) [H.IsTwoSided]
    (h : H ≤ H * Ring.jacobson R) : H = ⊥ := by
  have hfg : (opIdeal H).FG := IsNoetherian.noetherian _
  have key : ∀ y ∈ H * Ring.jacobson R,
      MulOpposite.op y ∈ Ring.jacobson Rᵐᵒᵖ • opIdeal H := by
    intro y hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro a ha b hb
      rw [MulOpposite.op_mul]
      exact Submodule.smul_mem_smul (op_mem_jacobson hb) (mem_opIdeal.2 ha)
    · intro a b ha hb
      rw [MulOpposite.op_add]
      exact add_mem ha hb
  have hle : opIdeal H ≤ Ring.jacobson Rᵐᵒᵖ • opIdeal H := by
    intro x hx
    have := key _ (h (mem_opIdeal.1 hx))
    simpa using this
  have hbot := Submodule.FG.eq_bot_of_le_jacobson_smul hfg hle
  rw [eq_bot_iff]
  intro x hx
  have hx' : MulOpposite.op x ∈ opIdeal H := mem_opIdeal.2 hx
  rw [hbot, Submodule.mem_bot] at hx'
  rw [Submodule.mem_bot]
  exact MulOpposite.op_injective (by simpa using hx')

/-- In a right noetherian ring, `J_ω * J = J_ω` forces `J_ω = 0`. -/
theorem jOmega_eq_bot_of_mul_jacobson_eq [IsNoetherianRing Rᵐᵒᵖ]
    (h : jOmega R * Ring.jacobson R = jOmega R) : jOmega R = ⊥ :=
  eq_bot_of_le_mul_jacobson _ h.ge

end Opposite

section Maps

variable {R S : Type*} [Ring R] [Ring S]

lemma jacobson_pow_le_comap (f : R →+* S) [RingHomSurjective f] (n : ℕ) :
    (Ring.jacobson R) ^ n ≤ Ideal.comap f ((Ring.jacobson S) ^ n) := by
  induction n with
  | zero => simp only [Submodule.pow_zero, Ideal.one_eq_top, Ideal.comap_top, le_refl]
  | succ n ih =>
    rw [Submodule.pow_succ, Submodule.pow_succ]
    refine Ideal.mul_le.2 fun r hr s hs => ?_
    rw [Ideal.mem_comap, map_mul]
    exact Ideal.mul_mem_mul (ih hr) (Ring.le_comap_jacobson f hs)

/-- A surjective ring map sends `J_ω` into `J_ω`. -/
lemma map_mem_jOmega (f : R →+* S) (hf : Function.Surjective f) {x : R} (hx : x ∈ jOmega R) :
    f x ∈ jOmega S := by
  haveI : RingHomSurjective f := ⟨hf⟩
  rw [Submodule.mem_iInf] at hx ⊢
  intro n
  exact jacobson_pow_le_comap f n (hx n)

end Maps

section Minimal

variable {R : Type u} [Ring R]

lemma jOmega_le_jacobson (R : Type*) [Ring R] : jOmega R ≤ Ring.jacobson R := by
  have := iInf_le (fun n : ℕ => (Ring.jacobson R) ^ n) 1
  simpa [Submodule.pow_one] using this

/-- **Minimal counterexample** (note 01 Prop 1). If a two-sided noetherian ring has
`J_ω ≠ 0`, then some quotient `R ⧸ I` by a two-sided ideal is two-sided noetherian, has
`J_ω ≠ 0`, `J_ω` lies in every nonzero two-sided ideal, and `J * J_ω = J_ω * J = J_ω² = 0`. -/
theorem exists_minimal_counterexample [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hR : jOmega R ≠ ⊥) :
    ∃ (I : Ideal R) (_ : I.IsTwoSided),
      IsNoetherianRing (R ⧸ I) ∧ IsNoetherianRing (R ⧸ I)ᵐᵒᵖ ∧
      jOmega (R ⧸ I) ≠ ⊥ ∧
      (∀ K : Ideal (R ⧸ I), K.IsTwoSided → K ≠ ⊥ → jOmega (R ⧸ I) ≤ K) ∧
      Ring.jacobson (R ⧸ I) * jOmega (R ⧸ I) = ⊥ ∧
      jOmega (R ⧸ I) * Ring.jacobson (R ⧸ I) = ⊥ ∧
      jOmega (R ⧸ I) * jOmega (R ⧸ I) = ⊥ := by
  classical
  let S : Set (Ideal R) := {I | ∃ _ : I.IsTwoSided, jOmega (R ⧸ I) ≠ ⊥}
  have hbot : (⊥ : Ideal R) ∈ S := by
    refine ⟨inferInstance, ?_⟩
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hR
    rw [Submodule.ne_bot_iff]
    refine ⟨Ideal.Quotient.mk ⊥ x,
      map_mem_jOmega _ Ideal.Quotient.mk_surjective hx, ?_⟩
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_bot]
    exact hx0
  obtain ⟨I, ⟨hI2, hIne⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian R R) S ⟨⊥, hbot⟩
  haveI := hI2
  -- noetherian on both sides
  haveI hL : IsNoetherianRing (R ⧸ I) :=
    isNoetherianRing_of_surjective R (R ⧸ I) (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  haveI hRt : IsNoetherianRing (R ⧸ I)ᵐᵒᵖ := by
    refine isNoetherianRing_of_surjective Rᵐᵒᵖ (R ⧸ I)ᵐᵒᵖ
      (RingHom.op (Ideal.Quotient.mk I)) ?_
    intro y
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective y.unop
    exact ⟨MulOpposite.op x, MulOpposite.unop_injective hx⟩
  -- minimality: `J_ω` lies in every nonzero two-sided ideal
  have hmin : ∀ K : Ideal (R ⧸ I), K.IsTwoSided → K ≠ ⊥ → jOmega (R ⧸ I) ≤ K := by
    intro K hK hK0
    haveI := hK
    let I' : Ideal R := Ideal.comap (Ideal.Quotient.mk I) K
    have hII' : I ≤ I' := by
      intro x hx
      show Ideal.Quotient.mk I x ∈ K
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]
      exact K.zero_mem
    have hlt : I < I' := by
      refine lt_of_le_of_ne hII' ?_
      intro heq
      apply hK0
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hx : x ∈ I' := hy
      rw [← heq] at hx
      rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
      exact hx
    have hI'S : I' ∉ S := fun h => hmax I' h hlt
    have hI'bot : jOmega (R ⧸ I') = ⊥ := by
      by_contra hne
      exact hI'S ⟨inferInstance, hne⟩
    intro y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hsurj : Function.Surjective (Ideal.Quotient.factor hII') := by
      intro z
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨Ideal.Quotient.mk I w, Ideal.Quotient.factor_mk hII' w⟩
    have h1 := map_mem_jOmega _ hsurj hy
    rw [hI'bot, Submodule.mem_bot, Ideal.Quotient.factor_mk,
      Ideal.Quotient.eq_zero_iff_mem] at h1
    exact h1
  have hJH : Ring.jacobson (R ⧸ I) * jOmega (R ⧸ I) = ⊥ := by
    by_contra hne
    have h1 : jOmega (R ⧸ I) ≤ Ring.jacobson (R ⧸ I) * jOmega (R ⧸ I) :=
      hmin _ inferInstance hne
    have h2 : Ring.jacobson (R ⧸ I) * jOmega (R ⧸ I) = jOmega (R ⧸ I) :=
      le_antisymm Ideal.mul_le_right h1
    exact hIne (jOmega_eq_bot_of_jacobson_mul_eq h2)
  have hHJ : jOmega (R ⧸ I) * Ring.jacobson (R ⧸ I) = ⊥ := by
    by_contra hne
    have h1 : jOmega (R ⧸ I) ≤ jOmega (R ⧸ I) * Ring.jacobson (R ⧸ I) :=
      hmin _ inferInstance hne
    exact hIne (eq_bot_of_le_mul_jacobson _ h1)
  have hHH : jOmega (R ⧸ I) * jOmega (R ⧸ I) = ⊥ := by
    rw [eq_bot_iff, ← hJH]
    exact Ideal.mul_mono_left (jOmega_le_jacobson _)
  exact ⟨I, hI2, hL, hRt, hIne, hmin, hJH, hHJ, hHH⟩

end Minimal

section Transfer

variable {R : Type u} [Ring R]

/-- **Module JC for `R ⧸ I`**, phrased over `R`: every finitely generated left `R`-module `M`
killed by `I` (i.e. every f.g. left `R ⧸ I`-module) has `⋂ₙ J(R⧸I)ⁿ M = 0`. The radical of
`R ⧸ I` acts on such `M` through its preimage `comap mk J(R ⧸ I)`. -/
def QuotientModuleJC (R : Type u) [Ring R] (I : Ideal R) [I.IsTwoSided] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Finite R M →
    I • (⊤ : Submodule R M) = ⊥ →
    ⨅ n : ℕ, ((Ideal.comap (Ideal.Quotient.mk I) (Ring.jacobson (R ⧸ I))) ^ n •
      (⊤ : Submodule R M)) = ⊥

lemma map_subtype_smul_top (N A : Ideal R) :
    Submodule.map N.subtype (A • (⊤ : Submodule R N)) = A * N := by
  rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
  rfl

/-- **Annihilator transfer** (note 02 Thm 2.1, mirrored to left modules): if `R` is left
noetherian, `I` is a two-sided ideal with `I * J(R)ᵏ = 0`, and `R ⧸ I` satisfies module JC
for f.g. left modules, then `⋂ₙ J(R)ⁿ = 0`. -/
theorem jOmega_eq_bot_of_annihilator_transfer [IsNoetherianRing R] (I : Ideal R) [I.IsTwoSided]
    (k : ℕ) (hk : I * (Ring.jacobson R) ^ k = ⊥) (hMJC : QuotientModuleJC R I) :
    jOmega R = ⊥ := by
  set L : Ideal R := Ideal.comap (Ideal.Quotient.mk I) (Ring.jacobson (R ⧸ I)) with hLdef
  have hJL : Ring.jacobson R ≤ L := Ring.le_comap_jacobson (Ideal.Quotient.mk I)
  set N : Ideal R := (Ring.jacobson R) ^ k with hNdef
  have hfin : Module.Finite R N := Module.Finite.iff_fg.2 (IsNoetherian.noetherian N)
  have hann : I • (⊤ : Submodule R N) = ⊥ := by
    rw [eq_bot_iff]
    intro m hm
    have h1 : (m : R) ∈ Submodule.map N.subtype (I • (⊤ : Submodule R N)) :=
      Submodule.mem_map_of_mem hm
    rw [map_subtype_smul_top, hk, Submodule.mem_bot] at h1
    rw [Submodule.mem_bot]
    exact Subtype.ext h1
  have hzero := hMJC N hfin hann
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_iInf] at hx
  let m : N := ⟨x, hx k⟩
  have hm : m ∈ ⨅ n : ℕ, (L ^ n • (⊤ : Submodule R N)) := by
    rw [Submodule.mem_iInf]
    intro n
    have h1 : x ∈ L ^ n * N := by
      have h2 : x ∈ (Ring.jacobson R) ^ (n + k) := hx (n + k)
      rw [Ideal.IsTwoSided.pow_add (I := Ring.jacobson R) n k] at h2
      exact Ideal.mul_mono_left (Ideal.pow_right_mono hJL n) h2
    rw [← map_subtype_smul_top] at h1
    obtain ⟨m', hm', hm'eq⟩ := h1
    have : m' = m := Subtype.ext hm'eq
    rw [← this]
    exact hm'
  rw [hzero, Submodule.mem_bot] at hm
  rw [Submodule.mem_bot]
  exact congrArg Subtype.val hm

end Transfer

section Bimodule

variable {R : Type u} [Ring R]

/-- **Bimodule witness** (note 04 Thm 4.1, minimal-counterexample direction). In the minimal
counterexample `R' = R ⧸ I` of `exists_minimal_counterexample`, the bimodule `M := J(R')` is
killed on both sides by `J_ω(R')` (so it is an `R' ⧸ J_ω`-bimodule), is finitely generated as
a left and as a right ideal, and `⋂ₙ M * J(R')ⁿ ⊇ J_ω(R') ≠ 0`. -/
theorem minimal_counterexample_bimodule_witness [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hR : jOmega R ≠ ⊥) :
    ∃ (I : Ideal R) (_ : I.IsTwoSided),
      jOmega (R ⧸ I) ≠ ⊥ ∧
      jOmega (R ⧸ I) * Ring.jacobson (R ⧸ I) = ⊥ ∧
      Ring.jacobson (R ⧸ I) * jOmega (R ⧸ I) = ⊥ ∧
      (Ring.jacobson (R ⧸ I)).FG ∧ (opIdeal (Ring.jacobson (R ⧸ I))).FG ∧
      jOmega (R ⧸ I) ≤ ⨅ n : ℕ, Ring.jacobson (R ⧸ I) * (Ring.jacobson (R ⧸ I)) ^ n := by
  obtain ⟨I, hI2, hL, hRt, hne, -, hJH, hHJ, -⟩ := exists_minimal_counterexample hR
  haveI := hI2
  haveI := hL
  haveI := hRt
  refine ⟨I, hI2, hne, hHJ, hJH, IsNoetherian.noetherian _, IsNoetherian.noetherian _, ?_⟩
  rw [le_iInf_iff]
  intro n
  have := iInf_le (fun n : ℕ => (Ring.jacobson (R ⧸ I)) ^ n) (n + 1)
  rw [Ideal.IsTwoSided.pow_succ] at this
  exact this

end Bimodule

end JacobsonConjecture

