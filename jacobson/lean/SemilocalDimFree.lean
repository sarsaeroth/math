/-
Copyright: see repository README.

# The dimension-free witness in the semilocal case (paper Corollary `cor:semilocaldimfree`)

Setting: `R` semilocal and noetherian on both sides, `H` a two-sided ideal playing the heart
(`H ≠ 0`, `H ⊆ Jⁿ` for all `n`, `J_ω ⊆ H`, `J H = H J = 0`), `A ⊇ H` a two-sided ideal with
`J^m A ⊆ H` (the stable annihilator ideal of `prop:stableann`).

* `exists_inf_jacobson_pow_le_of_semilocal` (**(AR_A) holds automatically**): `A ∩ Jᵏ ⊆ H` for
  some `k`. (`A/H` is a noetherian left module killed by `J^m`, hence artinian; the chain
  `(A ∩ Jᵏ + H)/H` stabilizes, and the stable value lies in `J_ω ⊆ H`.)
* `rK_pos_of_semilocal`: `0 < rK R` (otherwise `R` is right artinian and `J` is nilpotent).
* `rK_quotient_rann_le_zero`, `rK_quotient_rann_lt_of_semilocal` (**(a_d) holds
  automatically**): `R ⧸ r.ann(H)` is right artinian since `J ⊆ r.ann(H)`, so
  `rK (R ⧸ r.ann H) ≤ 0 < rK R`.
* `mul_self_eq_bot_of_heart`, `rK_eq_rK_quotient_of_heart`: `H² = 0` and `rK R = rK R̄`.
* `semilocaldimfree` (**Corollary `cor:semilocaldimfree`**): if moreover (s′) holds for some
  `d₀ ∈ P = l.ann(H)`, there are `k ≥ 1` and a right ideal `𝔡` with `d₀Jᵏ ⊆ 𝔡 ⊆ Jᵏ`, `𝔡 ∩ H = 0`
  such that `W = Jᵏ/𝔡` is killed by `H` (an `R̄`-module), has `Kdim W < rK R̄` (paper: `≤ d − 1`), and every `W/WJⁿ` is artinian
  (hence of finite length, `W` being noetherian). The witness statement `H ⊆ ⋂ₙ W Jⁿ`, image
  nonzero, is `dimfree_witness H k hHn 𝔡 h𝔡H` (its hypotheses are among those provided).

Not formalized: the class-level last sentence of the corollary ("consequently JC holds for all
semilocal noetherian rings provided …").
-/
import DimFree
import ZeroSocle
import Bounded

universe u

namespace JacobsonConjecture

open Deviation Submodule Function MulOpposite Ideal

variable {R : Type u} [Ring R]

private theorem kdimVal_zero_lt_one : (0 : WithTop (WithBot Ordinal.{u})) < 1 :=
  show (((0 : Ordinal.{u}) : WithBot Ordinal.{u}) : WithTop (WithBot Ordinal.{u})) <
      (((1 : Ordinal.{u}) : WithBot Ordinal.{u}) : WithTop (WithBot Ordinal.{u})) from
    WithTop.coe_lt_coe.2 (WithBot.coe_lt_coe.2 zero_lt_one)

section Semilocal

variable [IsSemilocalRing R] [IsNoetherianRing R]

/-- **(AR_A) in the semilocal case**: if `H ⊆ A`, `J^m A ⊆ H`, `J_ω ⊆ H` and `H ⊆ Jⁿ` for all
`n`, then `A ∩ Jᵏ ⊆ H` for some `k`. -/
theorem exists_inf_jacobson_pow_le_of_semilocal (H A : Ideal R) (hωH : jOmega R ≤ H)
    (hHn : ∀ n : ℕ, H ≤ Ring.jacobson R ^ n) {m : ℕ}
    (hA : ∀ y ∈ Ring.jacobson R ^ m, ∀ x ∈ A, y * x ∈ H) :
    ∃ k : ℕ, A ⊓ Ring.jacobson R ^ k ≤ H := by
  let Hc : Submodule R A := Submodule.comap A.subtype H
  have hann : Ring.jacobson R ^ m ≤ Module.annihilator R (↥A ⧸ Hc) := by
    intro y hy
    rw [Module.mem_annihilator]
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    rw [Submodule.mem_comap]
    exact hA y hy x x.2
  have : IsArtinian R (↥A ⧸ Hc) := IsSemilocalRing.isArtinian_of_jacobson_pow_le m _ hann
  let N : ℕ → Submodule R (↥A ⧸ Hc) := fun k =>
    Submodule.map Hc.mkQ (Submodule.comap A.subtype (Ring.jacobson R ^ k))
  obtain ⟨_, ⟨K, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal (Set.range N) ⟨_, ⟨0, rfl⟩⟩
  have hanti : ∀ k, K ≤ k → N k ≤ N K := fun k hk =>
    Submodule.map_mono (Submodule.comap_mono (Ideal.pow_le_pow_right hk))
  have heq : ∀ k, K ≤ k → N k = N K := fun k hk =>
    (hanti k hk).eq_or_lt.resolve_right (hmin _ ⟨k, rfl⟩)
  refine ⟨K, fun a ha => hωH (Submodule.mem_iInf _ |>.2 fun k => ?_)⟩
  obtain ⟨haA, haK⟩ := ha
  rcases le_total k K with hk | hk
  · exact Ideal.pow_le_pow_right hk haK
  have hmem : Hc.mkQ ⟨a, haA⟩ ∈ N k := by
    rw [heq k hk]
    exact Submodule.mem_map_of_mem (show ((⟨a, haA⟩ : A) : R) ∈ Ring.jacobson R ^ K from haK)
  obtain ⟨b, hb, hbeq⟩ := Submodule.mem_map.1 hmem
  have hba : (b : R) - a ∈ H := by
    have := (Submodule.Quotient.eq Hc).1 hbeq
    exact this
  have hb' : (b : R) ∈ Ring.jacobson R ^ k := hb
  have := sub_mem hb' (hHn k hba)
  rwa [sub_sub_cancel] at this

omit [IsSemilocalRing R] [IsNoetherianRing R] in
/-- In a semilocal ring with a nonzero ideal inside every `Jⁿ`, `0 < rK R`. -/
theorem rK_pos_of_semilocal (H : Ideal R) (hH : H ≠ ⊥)
    (hHn : ∀ n : ℕ, H ≤ Ring.jacobson R ^ n) : (0 : WithTop (WithBot Ordinal.{u})) < rK R := by
  by_contra h
  rw [not_lt] at h
  have : IsArtinianRing Rᵐᵒᵖ := isArtinian_of_kdim_lt_one (lt_of_le_of_lt h kdimVal_zero_lt_one)
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson Rᵐᵒᵖ
  apply hH
  rw [eq_bot_iff]
  intro x hx
  have hop : op x ∈ Ring.jacobson Rᵐᵒᵖ ^ n := (op_mem_jacobson_pow_iff n).2 (by simpa using hHn n hx)
  rw [hn, Submodule.zero_eq_bot, Submodule.mem_bot] at hop
  rw [Submodule.mem_bot]
  exact op_injective (by simpa using hop)

omit [IsNoetherianRing R] in
/-- If `H J = 0` then `R ⧸ r.ann(H)` is right artinian: `rK (R ⧸ r.ann H) ≤ 0`. -/
theorem rK_quotient_rann_le_zero [IsNoetherianRing Rᵐᵒᵖ] (H : Ideal R) [H.IsTwoSided]
    (hHJ : ∀ h ∈ H, ∀ j ∈ Ring.jacobson R, h * j = 0) :
    rK (R ⧸ rann H) ≤ (0 : WithTop (WithBot Ordinal.{u})) := by
  rw [rK_quotient_ring]
  have := IsSemilocalRing.op (R := R)
  have hann : Ring.jacobson Rᵐᵒᵖ ^ 1 ≤
      Module.annihilator Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ opIdeal (rann H)) := by
    intro y hy
    rw [Submodule.pow_one] at hy
    rw [Module.mem_annihilator]
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_opIdeal, mem_rann]
    intro s hs
    rw [smul_eq_mul, unop_mul, ← mul_assoc]
    exact hHJ _ (H.mul_mem_right _ hs) _ (unop_mem_jacobson hy)
  have hart : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ opIdeal (rann H)) :=
    IsSemilocalRing.isArtinian_of_jacobson_pow_le 1 _ hann
  rcases subsingleton_or_nontrivial (Rᵐᵒᵖ ⧸ opIdeal (rann H)) with hs | hs
  · rw [(kdim_eq_bot_iff).2 hs]
    exact bot_le
  · rw [kdim_eq_zero_iff.2 ⟨hs, hart⟩]
    exact le_of_eq rfl

omit [IsNoetherianRing R] in
/-- **(a_d) in the semilocal case**: `rK (R ⧸ r.ann H) < rK R`. -/
theorem rK_quotient_rann_lt_of_semilocal [IsNoetherianRing Rᵐᵒᵖ] (H : Ideal R) [H.IsTwoSided]
    (hH : H ≠ ⊥) (hHn : ∀ n : ℕ, H ≤ Ring.jacobson R ^ n)
    (hHJ : ∀ h ∈ H, ∀ j ∈ Ring.jacobson R, h * j = 0) : rK (R ⧸ rann H) < rK R :=
  lt_of_le_of_lt (rK_quotient_rann_le_zero H hHJ) (rK_pos_of_semilocal H hH hHn)

end Semilocal

omit [Ring R] in
theorem mul_self_eq_bot_of_heart {R : Type u} [Ring R] (H : Ideal R)
    (hHn : ∀ n : ℕ, H ≤ Ring.jacobson R ^ n)
    (hJH : ∀ j ∈ Ring.jacobson R, ∀ h ∈ H, j * h = 0) : H * H = ⊥ := by
  have h1 := hHn 1
  rw [Submodule.pow_one] at h1
  exact eq_bot_iff.2 (Submodule.mul_le.2 fun x hx y hy => by
    rw [Submodule.mem_bot]; exact hJH x (h1 hx) y hy)

/-- `rK R = rK R̄` for `R̄ = R ⧸ H` (`H² = 0`). -/
theorem rK_eq_rK_quotient_of_heart [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (H : Ideal R)
    [H.IsTwoSided] (hHn : ∀ n : ℕ, H ≤ Ring.jacobson R ^ n)
    (hJH : ∀ j ∈ Ring.jacobson R, ∀ h ∈ H, j * h = 0) : rK R = rK (R ⧸ H) :=
  rK_eq_rK_quotient_of_mul_self_eq_bot H (mul_self_eq_bot_of_heart H hHn hJH)

/-- **Corollary `cor:semilocaldimfree`.** Let `R` be semilocal and noetherian on both sides, `H`
a nonzero two-sided ideal with `H ⊆ Jⁿ` for all `n`, `J_ω ⊆ H`, `J H = H J = 0` (a semilocal
minimal counterexample with heart `H`), and `A ⊇ H` a two-sided ideal with `J^m A ⊆ H`. If
(s′) holds for some `d₀ ∈ l.ann(H)`, then there are `k ≥ 1` (with (AR_A) `A ∩ Jᵏ ⊆ H`) and a
right ideal `𝔡`, `d₀Jᵏ ⊆ 𝔡 ⊆ Jᵏ`, `𝔡 ∩ H = 0`, such that the right module `W = Jᵏ/𝔡` is killed
by `H` (so it is an `R ⧸ H`-module), has `Kdim W < rK (R ⧸ H)`, and every `W/WJⁿ` is artinian. -/
theorem semilocaldimfree [IsSemilocalRing R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (H A : Ideal R) [H.IsTwoSided] [A.IsTwoSided] (hH : H ≠ ⊥)
    (hHn : ∀ n : ℕ, H ≤ Ring.jacobson R ^ n) (hωH : jOmega R ≤ H)
    (hJH : ∀ j ∈ Ring.jacobson R, ∀ h ∈ H, j * h = 0)
    (hHJ : ∀ h ∈ H, ∀ j ∈ Ring.jacobson R, h * j = 0) (hHA : H ≤ A) {m : ℕ}
    (hA : ∀ y ∈ Ring.jacobson R ^ m, ∀ x ∈ A, y * x ∈ H) {d₀ : R} (hd₀ : d₀ ∈ lann H)
    (hs' : ∀ x : R, d₀ * x ∈ A → x ∈ A) :
    ∃ (k : ℕ) (D : Submodule Rᵐᵒᵖ Rᵐᵒᵖ), 1 ≤ k ∧
      A ⊓ Ring.jacobson R ^ k ≤ H ∧
      D ≤ opIdeal (Ring.jacobson R ^ k) ∧ (∀ x ∈ Ring.jacobson R ^ k, op (d₀ * x) ∈ D) ∧
      D ⊓ opIdeal H = ⊥ ∧
      (∀ h ∈ H, ∀ w : ↥(opIdeal (Ring.jacobson R ^ k)) ⧸
        D.comap (opIdeal (Ring.jacobson R ^ k)).subtype, op h • w = 0) ∧
      kdim Rᵐᵒᵖ (↥(opIdeal (Ring.jacobson R ^ k)) ⧸
        D.comap (opIdeal (Ring.jacobson R ^ k)).subtype) < rK (R ⧸ H) ∧
      ∀ n : ℕ, IsArtinian Rᵐᵒᵖ ((↥(opIdeal (Ring.jacobson R ^ k)) ⧸
        D.comap (opIdeal (Ring.jacobson R ^ k)).subtype) ⧸
          (Ring.jacobson Rᵐᵒᵖ ^ n • (⊤ : Submodule Rᵐᵒᵖ (↥(opIdeal (Ring.jacobson R ^ k)) ⧸
            D.comap (opIdeal (Ring.jacobson R ^ k)).subtype)))) := by
  obtain ⟨k₀, hAR₀⟩ := exists_inf_jacobson_pow_le_of_semilocal H A hωH hHn hA
  set k := k₀ + 1 with hk
  have hAR : A ⊓ Ring.jacobson R ^ k ≤ H :=
    le_trans (inf_le_inf_left _ (Ideal.pow_le_pow_right (Nat.le_succ k₀))) hAR₀
  have h0 : ∀ x ∈ Ring.jacobson R ^ k, d₀ * x ∈ H → d₀ * x = 0 := fun x hx hdx =>
    (mem_lann H).1 hd₀ x (hAR ⟨hs' x (hHA hdx), hx⟩)
  obtain ⟨D, hDK, hKD, hDH, -⟩ := exists_dimfree_submodule H (Ring.jacobson R ^ k) h0
  refine ⟨k, D, Nat.le_add_left 1 k₀, hAR, hDK, hKD, hDH, ?_, ?_, fun n => ?_⟩
  · -- `W H = 0`: `Jᵏ H ⊆ J H = 0` since `k ≥ 1`
    intro h hh w
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ w
    rw [← map_smul]
    have hv : op h • v = 0 := by
      apply Subtype.ext
      show op h * (v : Rᵐᵒᵖ) = 0
      apply unop_injective
      rw [unop_mul, unop_op, unop_zero]
      have hvJ : (v : Rᵐᵒᵖ).unop ∈ Ring.jacobson R := by
        have := mem_opIdeal.mp v.2
        exact Ideal.pow_le_self (Nat.succ_ne_zero k₀) this
      exact hJH _ hvJ h hh
    rw [hv, map_zero]
  · rw [← rK_eq_rK_quotient_of_heart H hHn hJH]
    exact dimfree H A k (hHn k) hHA hs' hAR D hDK hKD hDH
      (rK_quotient_rann_lt_of_semilocal H hH hHn hHJ) le_rfl
  · have := IsSemilocalRing.op (R := R)
    refine IsSemilocalRing.isArtinian_of_jacobson_pow_le n _ fun y hy => ?_
    rw [Module.mem_annihilator]
    intro z
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hy Submodule.mem_top


end JacobsonConjecture
