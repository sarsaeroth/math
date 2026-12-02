/-
Copyright: see repository README.

# Left/right symmetry of the radical, and two-sided criteria

* `mem_jacobson_op_iff`: `op x ∈ J(Rᵐᵒᵖ) ↔ x ∈ J(R)` (the reverse of `op_mem_jacobson`).
* `op_mem_jacobson_pow_iff`, `jOmega_op_eq_bot_iff`: the same for powers of the radical and for
  `J_ω`, so Jacobson's conjecture for `R` and for `Rᵐᵒᵖ` are the same statement.
* `jOmega_eq_bot_of_annihilator_transfer_right`: annihilator transfer (paper Thm 4.1) in its
  right-module form `Jᵏ * I = 0`.
* `jOmega_eq_bot_of_twoSided_AR`, `jOmega_eq_bot_of_twoSided_AR_left`: if `J` has the
  Artin–Rees property with respect to two-sided ideals (on one side), then `J_ω = 0`
  (paper Prop. C, the direction "two-sided AR ⇒ JC").
* `eq_bot_of_le_mul_add_mul`: in a ring noetherian on both sides, a two-sided ideal `L` with
  `L ≤ J L + L J` is `0` (paper Prop. "local degeneracy", note 42.2).
* `pow_jacobson_ne_succ`: if `0 ≠ H ≤ Jⁿ` for all `n`, the powers of `J` strictly decrease
  (paper Prop. RvsRb (a)).
* `jacobson_pow_inf_dichotomy`: `Jⁿ ⊓ H ∈ {0, H}` when `H` is the unique minimal ideal
  (paper Prop. 3′).
-/
import Reductions

namespace JacobsonConjecture

open Ideal

section Symmetry

variable {R : Type*} [Ring R]

/-- If `x * y + 1` has a left inverse for every `y`, then `x ∈ J(R)`. -/
lemma mem_jacobson_of_forall_left_inv {x : R} (h : ∀ y : R, ∃ v : R, v * (x * y + 1) = 1) :
    x ∈ Ring.jacobson R := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  obtain ⟨v, hv⟩ := h y
  refine ⟨1 - y * v * x, ?_⟩
  rw [Submodule.mem_bot]
  calc (1 - y * v * x) * y * x + (1 - y * v * x) - 1
        = y * x - y * (v * (x * y + 1)) * x := by noncomm_ring
    _ = 0 := by rw [hv]; noncomm_ring

/-- Left/right symmetry of the Jacobson radical. -/
theorem mem_jacobson_op_iff {x : R} :
    MulOpposite.op x ∈ Ring.jacobson Rᵐᵒᵖ ↔ x ∈ Ring.jacobson R := by
  refine ⟨fun hx => ?_, op_mem_jacobson⟩
  apply mem_jacobson_of_forall_left_inv
  intro y
  obtain ⟨v, -, hv2⟩ := exists_inv_mul_add_one hx (MulOpposite.op y)
  refine ⟨v.unop, ?_⟩
  have := congrArg MulOpposite.unop hv2
  simpa [MulOpposite.unop_mul, MulOpposite.unop_add] using this

lemma unop_mem_jacobson {x : Rᵐᵒᵖ} (hx : x ∈ Ring.jacobson Rᵐᵒᵖ) :
    x.unop ∈ Ring.jacobson R :=
  mem_jacobson_op_iff.1 (by simpa using hx)

/-- The powers of `J(Rᵐᵒᵖ)` are the opposites of the powers of `J(R)`. -/
theorem op_mem_jacobson_pow_iff (n : ℕ) {x : Rᵐᵒᵖ} :
    x ∈ (Ring.jacobson Rᵐᵒᵖ) ^ n ↔ x.unop ∈ (Ring.jacobson R) ^ n := by
  induction n generalizing x with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ n ih =>
    constructor
    · intro hx
      rw [Ideal.IsTwoSided.pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        rw [MulOpposite.unop_mul, Submodule.pow_succ]
        exact Ideal.mul_mem_mul ((ih).1 hb) (unop_mem_jacobson ha)
      · intro a b ha hb
        rw [MulOpposite.unop_add]
        exact add_mem ha hb
    · intro hx
      have key : ∀ y ∈ (Ring.jacobson R) ^ n * Ring.jacobson R,
          MulOpposite.op y ∈ (Ring.jacobson Rᵐᵒᵖ) ^ (n + 1) := by
        intro y hy
        refine Submodule.mul_induction_on hy ?_ ?_
        · intro a ha b hb
          rw [MulOpposite.op_mul, Ideal.IsTwoSided.pow_succ]
          exact Ideal.mul_mem_mul (op_mem_jacobson hb) ((ih).2 (by simpa using ha))
        · intro a b ha hb
          rw [MulOpposite.op_add]
          exact add_mem ha hb
      have := key _ (by rwa [Submodule.pow_succ] at hx)
      simpa using this

theorem op_mem_jOmega_iff {x : Rᵐᵒᵖ} : x ∈ jOmega Rᵐᵒᵖ ↔ x.unop ∈ jOmega R := by
  simp only [jOmega, Submodule.mem_iInf]
  exact forall_congr' fun n => op_mem_jacobson_pow_iff n

/-- Jacobson's conjecture for `R` and for `Rᵐᵒᵖ` are the same statement. -/
theorem jOmega_op_eq_bot_iff : jOmega Rᵐᵒᵖ = ⊥ ↔ jOmega R = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro x hx
    have : MulOpposite.op x ∈ jOmega Rᵐᵒᵖ := op_mem_jOmega_iff.2 (by simpa using hx)
    rw [h, Submodule.mem_bot] at this
    rw [Submodule.mem_bot]
    exact MulOpposite.op_injective (by simpa using this)
  · intro h
    rw [eq_bot_iff]
    intro x hx
    have := op_mem_jOmega_iff.1 hx
    rw [h, Submodule.mem_bot] at this
    rw [Submodule.mem_bot]
    exact MulOpposite.unop_injective (by simpa using this)

end Symmetry

section RightTransfer

universe u

variable {R : Type u} [Ring R]

instance (I : Ideal R) [I.IsTwoSided] : (opIdeal I).IsTwoSided :=
  ⟨fun b ha => by
    rw [mem_opIdeal] at ha ⊢
    rw [MulOpposite.unop_mul]
    exact I.mul_mem_left _ ha⟩

/-- **Annihilator transfer, right-module form** (paper Thm 4.1). Let `R` be right noetherian
and `I` a two-sided ideal with `Jᵏ * I = 0`. If `R ⧸ I` satisfies module JC for finitely
generated *right* modules (encoded as left `Rᵐᵒᵖ`-modules killed by `Iᵒᵖ`), then
`⋂ₙ Jⁿ = 0`. -/
theorem jOmega_eq_bot_of_annihilator_transfer_right [IsNoetherianRing Rᵐᵒᵖ] (I : Ideal R)
    [I.IsTwoSided] (k : ℕ) (hk : (Ring.jacobson R) ^ k * I = ⊥)
    (hMJC : QuotientModuleJC Rᵐᵒᵖ (opIdeal I)) : jOmega R = ⊥ := by
  have hk' : opIdeal I * (Ring.jacobson Rᵐᵒᵖ) ^ k = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [Submodule.mem_bot]
      apply MulOpposite.unop_injective
      have hmem : b.unop * a.unop ∈ (Ring.jacobson R) ^ k * I :=
        Ideal.mul_mem_mul ((op_mem_jacobson_pow_iff k).1 hb) (mem_opIdeal.1 ha)
      rw [hk, Submodule.mem_bot] at hmem
      simpa [MulOpposite.unop_mul] using hmem
    · intro a b ha hb
      rw [Submodule.mem_bot] at ha hb ⊢
      rw [ha, hb, add_zero]
  exact jOmega_op_eq_bot_iff.1
    (jOmega_eq_bot_of_annihilator_transfer (opIdeal I) k hk' hMJC)

end RightTransfer

section TwoSided

variable {R : Type*} [Ring R]

instance : (jOmega R).IsTwoSided := by
  unfold jOmega; infer_instance

/-- **Two-sided Artin–Rees ⇒ JC** (paper Prop. C, one direction; right version). If `R` is
right noetherian and `J` has the right Artin–Rees property for two-sided ideals
(`A ∩ Jⁿ ⊆ A J` for some `n`), then `J_ω = 0`. Only the instance `A = J_ω` is used. -/
theorem jOmega_eq_bot_of_twoSided_AR [IsNoetherianRing Rᵐᵒᵖ]
    (hAR : ∀ (A : Ideal R), A.IsTwoSided → ∃ n : ℕ,
      A ⊓ (Ring.jacobson R) ^ n ≤ A * Ring.jacobson R) : jOmega R = ⊥ := by
  obtain ⟨n, hn⟩ := hAR (jOmega R) inferInstance
  apply eq_bot_of_le_mul_jacobson
  have hle : jOmega R ≤ (Ring.jacobson R) ^ n := iInf_le _ n
  calc jOmega R = jOmega R ⊓ (Ring.jacobson R) ^ n := (inf_eq_left.2 hle).symm
    _ ≤ jOmega R * Ring.jacobson R := hn

/-- Left version of `jOmega_eq_bot_of_twoSided_AR`. -/
theorem jOmega_eq_bot_of_twoSided_AR_left [IsNoetherianRing R]
    (hAR : ∀ (A : Ideal R), A.IsTwoSided → ∃ n : ℕ,
      A ⊓ (Ring.jacobson R) ^ n ≤ Ring.jacobson R * A) : jOmega R = ⊥ := by
  obtain ⟨n, hn⟩ := hAR (jOmega R) inferInstance
  apply jOmega_eq_bot_of_jacobson_mul_eq
  have hle : jOmega R ≤ (Ring.jacobson R) ^ n := iInf_le _ n
  refine le_antisymm (Submodule.mul_le.2 fun a _ b hb => (jOmega R).mul_mem_left a hb) ?_
  calc jOmega R = jOmega R ⊓ (Ring.jacobson R) ^ n := (inf_eq_left.2 hle).symm
    _ ≤ Ring.jacobson R * jOmega R := hn

/-- **Local degeneracy** (paper, note 42.2). In a ring noetherian on both sides, a two-sided
ideal `L` with `L ≤ J L + L J` is zero. -/
theorem eq_bot_of_le_mul_add_mul [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (L : Ideal R)
    [L.IsTwoSided] (h : L ≤ Ring.jacobson R * L ⊔ L * Ring.jacobson R) : L = ⊥ := by
  -- Step 1: `L ≤ J L`, by Nakayama for the right module `L / J L`.
  set N : Submodule Rᵐᵒᵖ Rᵐᵒᵖ := opIdeal L
  set N' : Submodule Rᵐᵒᵖ Rᵐᵒᵖ := opIdeal (Ring.jacobson R * L)
  have hNN : N ≤ N' ⊔ Ring.jacobson Rᵐᵒᵖ • N := by
    intro x hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (h (mem_opIdeal.1 hx))
    have hb' : ∀ y ∈ L * Ring.jacobson R,
        MulOpposite.op y ∈ Ring.jacobson Rᵐᵒᵖ • N := by
      intro y hy
      refine Submodule.mul_induction_on hy ?_ ?_
      · intro l hl j hj
        rw [MulOpposite.op_mul]
        exact Submodule.smul_mem_smul (op_mem_jacobson hj) (mem_opIdeal.2 (by simpa using hl))
      · intro p q hp hq
        rw [MulOpposite.op_add]
        exact add_mem hp hq
    have hx' : x = MulOpposite.op a + MulOpposite.op b := by
      apply MulOpposite.unop_injective
      simp [hab]
    rw [hx']
    exact Submodule.add_mem_sup (mem_opIdeal.2 (by simpa using ha)) (hb' b hb)
  have hQfg : (N.map N'.mkQ).FG := (IsNoetherian.noetherian N).map _
  have hQ : N.map N'.mkQ ≤ Ring.jacobson Rᵐᵒᵖ • N.map N'.mkQ := by
    have := Submodule.map_mono (f := N'.mkQ) hNN
    rwa [Submodule.map_sup, Submodule.map_smul'', Submodule.mkQ_map_self, bot_sup_eq] at this
  have hQ0 := Submodule.FG.eq_bot_of_le_jacobson_smul hQfg hQ
  have hLJL : L ≤ Ring.jacobson R * L := by
    intro x hx
    have hmem : N'.mkQ (MulOpposite.op x) ∈ N.map N'.mkQ :=
      Submodule.mem_map_of_mem (mem_opIdeal.2 (by simpa using hx))
    rw [hQ0, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem
    simpa using mem_opIdeal.1 hmem
  -- Step 2: left Nakayama.
  have hfg : L.FG := IsNoetherian.noetherian _
  exact Submodule.FG.eq_bot_of_le_jacobson_smul hfg hLJL

/-- If `0 ≠ H ≤ Jⁿ` for all `n` (e.g. `H = J_ω` in a counterexample), the powers of `J`
strictly decrease; in particular `J` is not nilpotent (left noetherian suffices). -/
theorem pow_jacobson_ne_succ [IsNoetherianRing R] (H : Ideal R) (hH : H ≠ ⊥)
    (hHpow : ∀ n : ℕ, H ≤ (Ring.jacobson R) ^ n) (n : ℕ) :
    (Ring.jacobson R) ^ (n + 1) ≠ (Ring.jacobson R) ^ n := by
  intro heq
  set Jn := (Ring.jacobson R) ^ n
  have hJn : Ring.jacobson R * Jn = Jn := by
    rw [← Ideal.IsTwoSided.pow_succ]; exact heq
  have hfg : Jn.FG := IsNoetherian.noetherian _
  have hJn0 : Jn = ⊥ := Submodule.FG.eq_bot_of_le_jacobson_smul hfg hJn.ge
  exact hH (eq_bot_iff.2 (hJn0 ▸ hHpow n))

/-- **Dichotomy** (paper Prop. 3′). If `H` is contained in every nonzero two-sided ideal, then
for each `n` the ideal `Jⁿ ⊓ H` is `⊥` or `H`. -/
theorem jacobson_pow_inf_dichotomy (H : Ideal R)
    (hmin : ∀ A : Ideal R, A.IsTwoSided → A ≠ ⊥ → H ≤ A) [H.IsTwoSided] (n : ℕ) :
    (Ring.jacobson R) ^ n ⊓ H = ⊥ ∨ (Ring.jacobson R) ^ n ⊓ H = H := by
  by_cases h : (Ring.jacobson R) ^ n ⊓ H = ⊥
  · exact Or.inl h
  · refine Or.inr (le_antisymm inf_le_right (le_inf ?_ le_rfl))
    have h2 : ((Ring.jacobson R) ^ n ⊓ H).IsTwoSided :=
      ⟨fun b ha => ⟨Ideal.mul_mem_right b _ ha.1, Ideal.mul_mem_right b _ ha.2⟩⟩
    have := hmin _ h2 h
    exact le_trans this inf_le_left

end TwoSided

end JacobsonConjecture
