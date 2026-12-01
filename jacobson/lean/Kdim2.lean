/-
Copyright: see repository README.

# Krull dimension two with `R̄` semiprime (paper Theorem `thm:kdim2`, Prop. `prop:semiprimeRb`)

Setting (a minimal counterexample with `R̄ = R ⧸ H` semiprime, as explicit hypotheses): `R`
noetherian on both sides, `H ≠ 0` two-sided with `H ⊆ Jⁿ` for all `n`, `J H = H J = 0`,
`H` semiprime (so `R̄` is a semiprime ring), and `J_ω(R̄) = 0` (JC for `R̄`).

* `ne_top_of_heart`, `le_rann_of_heart`: bookkeeping (`H ≠ R`, `H ⊆ r.ann H`).
* `semiprimeRb_c` (**Proposition `prop:semiprimeRb`(c)**, both halves, regular elements from (b)).
* `semiprimeRb_e` (**Proposition `prop:semiprimeRb`(e)**, now without the regular element as
  hypothesis: (b) supplies it): `rK(R/Q) < rK(R̄)` and `Kdim(H_R) < rK(R̄)`; with `rK R ≤ 2`
  these are `≤ 1`. `semiprimeRb_e_left`: `lK(R/P) < lK(R̄)` (the left statement), via
  `lK_lt_of_surjective_of_mem_ker`.
* `heartImage H D`: the image `H̃ = (H + 𝔡)/𝔡` of `H` in `W = J/𝔡`.
* `thm_kdim2` (**Theorem `thm:kdim2`**): there are `d ∈ P` regular modulo `H` and a right ideal
  `𝔡` with `dJ ⊆ 𝔡 ⊆ J`, maximal subject to `𝔡 ∩ H = 0`, such that `W = J/𝔡` (a right
  `R̄`-module: `W H = 0`) satisfies (i) `Kdim W < 2`, (ii) `H̃` is essential in `W` and
  `H̃ J = 0`, (iii) `H̃ ⊆ W Jⁿ` for all `n`, and `H̃ ≠ 0`.
* `MJC1Quot H` (the condition (MJC¹_sp) for `R̄`, stated with right `R`-modules killed by `H`:
  `R̄`-modules are exactly these, with the same submodule lattice and `W J(R̄)ⁿ = W Jⁿ`), and
  `not_MJC1Quot_of_kdim2`: under the hypotheses of `thm:kdim2`, `R̄` violates (MJC¹_sp).
  Equivalently (MJC¹_sp) excludes minimal counterexamples of right Krull dimension `≤ 2` with
  `R̄` semiprime.
-/
import TorsionFreeEmbed
import DimFree
import MinimalKdim

universe u

namespace JacobsonConjecture

open Deviation Submodule Function MulOpposite Ideal nonZeroDivisors

/-- The drop lemma for factor rings, left form: a surjection killing `c` with `l.ann(c) = 0`
lowers the left Krull dimension. -/
theorem lK_lt_of_surjective_of_mem_ker {A B : Type u} [Ring A] [Ring B] [Nontrivial A]
    [IsNoetherianRing A] (f : A →+* B) (hf : Surjective f) {c : A} (hc : f c = 0)
    (hreg : ∀ x : A, x * c = 0 → x = 0) : lK B < lK A := by
  rw [lK_eq_kdim_quotient_ker f hf]
  refine lt_of_le_of_lt ?_ (lK_quotient_span_lt c hreg)
  rw [kdim_quotient, kdim_quotient]
  refine dev_mono_interval ?_ le_top le_rfl
  rw [Submodule.span_singleton_le_iff_mem, RingHom.mem_ker]
  exact hc

variable {R : Type u} [Ring R] {H : Ideal R} [H.IsTwoSided]

omit [H.IsTwoSided] in
theorem ne_top_of_heart (hH : H ≠ ⊥) (hHn : ∀ n : ℕ, H ≤ Ring.jacobson R ^ n)
    (hHJ : ∀ h ∈ H, ∀ j ∈ Ring.jacobson R, h * j = 0) : H ≠ ⊤ := by
  intro htop
  have h1 : (1 : R) ∈ H := htop ▸ Submodule.mem_top
  have hJ1 : (1 : R) ∈ Ring.jacobson R := by
    have := hHn 1 h1
    rwa [Submodule.pow_one] at this
  have h11 : (1 : R) = 0 := by simpa using hHJ 1 h1 1 hJ1
  apply hH
  rw [eq_bot_iff]
  intro x _
  rw [Submodule.mem_bot, ← one_mul x, h11, zero_mul]

theorem le_rann_of_heart (hHn : ∀ n : ℕ, H ≤ Ring.jacobson R ^ n)
    (hHJ : ∀ h ∈ H, ∀ j ∈ Ring.jacobson R, h * j = 0) : H ≤ rann H := fun x hx =>
  mem_rann.mpr fun s hs => hHJ s hs x (by simpa [Submodule.pow_one] using hHn 1 hx)

variable [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]

/-- **Proposition `prop:semiprimeRb`(c)**: `r.ann_R(P) = H = l.ann_R(Q)` (`P = l.ann H`,
`Q = r.ann H`), with the regular elements supplied by (b). -/
theorem semiprimeRb_c (hsp : IsSemiprimeTwoSided H) (hJC : jOmega (R ⧸ H) = ⊥)
    (hHn : ∀ n : ℕ, H ≤ Ring.jacobson R ^ n)
    (hJH : ∀ j ∈ Ring.jacobson R, ∀ h ∈ H, j * h = 0)
    (hHJ : ∀ h ∈ H, ∀ j ∈ Ring.jacobson R, h * j = 0) :
    (∀ x : R, (∀ p ∈ lann H, p * x = 0) ↔ x ∈ H) ∧
      (∀ x : R, (∀ q ∈ rann H, x * q = 0) ↔ x ∈ H) := by
  obtain ⟨d, hdP, hd⟩ :=
    exists_mem_lann_regMod H hsp (jc_quotient_elementwise H hJC) hHn hHJ
  obtain ⟨c, hcQ, hc⟩ :=
    exists_mem_rann_regMod H hsp (jc_quotient_elementwise H hJC) hHn hJH
  refine ⟨fun x => mem_iff_forall_mul_eq_zero_of_regular H (lann H)
    (fun p hp h hh => hp h hh) hdP (fun y => (hd y).1) x, fun x => ⟨fun h => ?_,
    fun hx q hq => mem_rann.mp hq x hx⟩⟩
  exact (hc x).2 (by rw [h c hcQ]; exact H.zero_mem)

/-- **Proposition `prop:semiprimeRb`(e)**: `rK(R/Q) < rK(R̄)` and `Kdim(H_R) < rK(R̄)`
(`Q = r.ann H`). -/
theorem semiprimeRb_e (hH : H ≠ ⊥) (hsp : IsSemiprimeTwoSided H) (hJC : jOmega (R ⧸ H) = ⊥)
    (hHn : ∀ n : ℕ, H ≤ Ring.jacobson R ^ n)
    (hJH : ∀ j ∈ Ring.jacobson R, ∀ h ∈ H, j * h = 0)
    (hHJ : ∀ h ∈ H, ∀ j ∈ Ring.jacobson R, h * j = 0) :
    rK (R ⧸ rann H) < rK (R ⧸ H) ∧ kdim Rᵐᵒᵖ (opIdeal H) < rK (R ⧸ H) := by
  obtain ⟨c, hcQ, hc⟩ :=
    exists_mem_rann_regMod H hsp (jc_quotient_elementwise H hJC) hHn hJH
  have hreg : ∀ x : R, c * x ∈ H → x ∈ H := fun x => (hc x).1
  have hHtop := ne_top_of_heart hH hHn hHJ
  have hHQ := le_rann_of_heart hHn hHJ
  exact ⟨rK_quotient_lt_of_regular H (rann H) hHQ hHtop hcQ hreg,
    kdim_heart_lt_of_regular H hHtop hcQ hHQ hreg⟩

/-- **Proposition `prop:semiprimeRb`(e)**, left statement: `lK(R/P) < lK(R̄)` (`P = l.ann H`). -/
theorem semiprimeRb_e_left (hH : H ≠ ⊥) (hsp : IsSemiprimeTwoSided H)
    (hJC : jOmega (R ⧸ H) = ⊥) (hHn : ∀ n : ℕ, H ≤ Ring.jacobson R ^ n)
    (hHJ : ∀ h ∈ H, ∀ j ∈ Ring.jacobson R, h * j = 0) :
    lK (R ⧸ lann H) < lK (R ⧸ H) := by
  obtain ⟨d, hdP, hd⟩ :=
    exists_mem_lann_regMod H hsp (jc_quotient_elementwise H hJC) hHn hHJ
  have hHtop := ne_top_of_heart hH hHn hHJ
  have hHP : H ≤ lann H := fun x hx h hh => hHJ x hx h (by simpa [Submodule.pow_one] using hHn 1 hh)
  have : Nontrivial (R ⧸ H) := nontrivial_quotient hHtop
  have : IsNoetherianRing (R ⧸ H) := isNoetherianRing_quotient_of H
  have hsurj : Surjective (Ideal.Quotient.factor hHP) := by
    intro z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Ideal.Quotient.mk H w, Ideal.Quotient.factor_mk hHP w⟩
  refine lK_lt_of_surjective_of_mem_ker (Ideal.Quotient.factor hHP) hsurj
    (c := Ideal.Quotient.mk H d) ?_ ?_
  · rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hdP
  · intro x' hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x'
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hd x).2 hx)

variable (H) in
/-- The image `H̃ = (H + 𝔡)/𝔡` of `H` in `W = J/𝔡` (right modules, i.e. `Rᵐᵒᵖ`-modules). -/
def heartImage (D : Submodule Rᵐᵒᵖ Rᵐᵒᵖ) :
    Submodule Rᵐᵒᵖ (↥(opIdeal (Ring.jacobson R)) ⧸ D.comap (opIdeal (Ring.jacobson R)).subtype) :=
  Submodule.map (D.comap (opIdeal (Ring.jacobson R)).subtype).mkQ
    (Submodule.comap (opIdeal (Ring.jacobson R)).subtype (opIdeal H))

/-- **Theorem `thm:kdim2`.** Let `R` be a minimal counterexample (hypotheses as in the module
docstring) with `rK R ≤ 2` and `R̄` semiprime. Then some `d ∈ P = l.ann H` is regular modulo `H`,
and there is a right ideal `𝔡` with `dJ ⊆ 𝔡 ⊆ J`, maximal subject to `𝔡 ∩ H = 0`; the right
module `W = J/𝔡` is killed by `H` (an `R̄`-module) and
(i) `Kdim W < 2`;
(ii) `H̃ = (H + 𝔡)/𝔡` is essential in `W`, and `H̃ J = 0`;
(iii) `H̃ ⊆ W Jⁿ` for all `n`, and `H̃ ≠ 0`. -/
theorem thm_kdim2 (hH : H ≠ ⊥) (hsp : IsSemiprimeTwoSided H) (hJC : jOmega (R ⧸ H) = ⊥)
    (hHn : ∀ n : ℕ, H ≤ Ring.jacobson R ^ n)
    (hJH : ∀ j ∈ Ring.jacobson R, ∀ h ∈ H, j * h = 0)
    (hHJ : ∀ h ∈ H, ∀ j ∈ Ring.jacobson R, h * j = 0) (hd2 : rK R ≤ 2) :
    ∃ d ∈ lann H, RegMod H d ∧ ∃ D : Submodule Rᵐᵒᵖ Rᵐᵒᵖ,
      D ≤ opIdeal (Ring.jacobson R) ∧ (∀ x ∈ Ring.jacobson R, op (d * x) ∈ D) ∧
      D ⊓ opIdeal H = ⊥ ∧
      (∀ D' : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, D ≤ D' → D' ≤ opIdeal (Ring.jacobson R) →
        D' ⊓ opIdeal H = ⊥ → D' = D) ∧
      (∀ h ∈ H, ∀ w : ↥(opIdeal (Ring.jacobson R)) ⧸ D.comap (opIdeal (Ring.jacobson R)).subtype,
        op h • w = 0) ∧
      kdim Rᵐᵒᵖ (↥(opIdeal (Ring.jacobson R)) ⧸ D.comap (opIdeal (Ring.jacobson R)).subtype) < 2 ∧
      IsEssential (heartImage H D) ∧
      (∀ w ∈ heartImage H D, ∀ j ∈ Ring.jacobson R, op j • w = 0) ∧
      (∀ n : ℕ, heartImage H D ≤
        Ring.jacobson Rᵐᵒᵖ ^ n •
          (⊤ : Submodule Rᵐᵒᵖ
            (↥(opIdeal (Ring.jacobson R)) ⧸ D.comap (opIdeal (Ring.jacobson R)).subtype))) ∧
      heartImage H D ≠ ⊥ := by
  let J := Ring.jacobson R
  let K := opIdeal J
  have hJC' := jc_quotient_elementwise H hJC
  obtain ⟨d, hdP, hd⟩ := exists_mem_lann_regMod H hsp hJC' hHn hHJ
  have hreg : ∀ x : R, d * x ∈ H → x ∈ H := fun x => (hd x).1
  have hHJ1 : H ≤ J := by simpa [Submodule.pow_one] using hHn 1
  -- `𝔡` exists (Lemma `lem:Hcr`: `dJ ∩ H = 0`)
  obtain ⟨D, hDK, hKD, hDH, hmax⟩ := exists_dimfree_submodule H J (d₀ := d)
    fun x _ hx => inf_span_eq_zero_of_rann H (fun h hh => (mem_lann H).mp hdP h hh) hreg hx
  let W := ↥K ⧸ D.comap K.subtype
  let π : ↥K →ₗ[Rᵐᵒᵖ] W := (D.comap K.subtype).mkQ
  -- Krull dimension of `H_R`
  have hkH : kdim Rᵐᵒᵖ (opIdeal H) < 2 :=
    lt_of_lt_of_le (semiprimeRb_e hH hsp hJC hHn hJH hHJ).2
      ((rK_quotient_ring_le H).trans hd2)
  refine ⟨d, hdP, hd, D, hDK, hKD, hDH, hmax, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `W H = 0`
    intro h hh w
    obtain ⟨v, rfl⟩ := (D.comap K.subtype).mkQ_surjective w
    rw [← map_smul]
    have : op h • v = 0 := by
      apply Subtype.ext
      show op h * (v : Rᵐᵒᵖ) = 0
      apply unop_injective
      rw [unop_mul, unop_op, unop_zero]
      exact hJH _ (mem_opIdeal.mp v.2) h hh
    rw [this, map_zero]
  · -- (i)
    show kdim Rᵐᵒᵖ (↥K ⧸ D.comap K.subtype) < 2
    rw [kdim_subquotient _ _ hDK]
    refine dev_lt_of_mul_regular (H := opIdeal H) (K := K) (d₀ := op d)
      (fun x hx => mem_opIdeal.2 (hHJ1 (mem_opIdeal.1 hx))) ?_ hDK ?_ hDH hkH hd2
    · intro x _ hxH
      rw [mem_opIdeal, unop_mul, unop_op] at hxH
      exact mem_opIdeal.2 (hreg _ hxH)
    · intro x hx
      have := hKD x.unop (mem_opIdeal.1 hx)
      rwa [op_mul, op_unop] at this
  · -- (ii) essential
    intro L hL
    let X : Submodule Rᵐᵒᵖ Rᵐᵒᵖ := (L.comap π).map K.subtype
    have hDX : D ≤ X := fun y hy => ⟨⟨y, hDK hy⟩, by
      show π ⟨y, hDK hy⟩ ∈ L
      rw [show π ⟨y, hDK hy⟩ = 0 from (Submodule.Quotient.mk_eq_zero _).2 hy]
      exact L.zero_mem, rfl⟩
    have hXK : X ≤ K := by
      rintro _ ⟨w, -, rfl⟩
      exact w.2
    have hXH : X ⊓ opIdeal H = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨⟨w, hwL, rfl⟩, hwH⟩
      have hπ : π w ∈ heartImage H D := ⟨w, hwH, rfl⟩
      have h0 : π w = 0 := Submodule.disjoint_def.mp hL _ hπ hwL
      have hwD : (w : Rᵐᵒᵖ) ∈ D := (Submodule.Quotient.mk_eq_zero (D.comap K.subtype)).1 h0
      have : (w : Rᵐᵒᵖ) ∈ D ⊓ opIdeal H := ⟨hwD, hwH⟩
      rwa [hDH] at this
    have hXD := hmax X hDX hXK hXH
    rw [eq_bot_iff]
    intro l hl
    obtain ⟨w, rfl⟩ := (D.comap K.subtype).mkQ_surjective l
    have hwX : (w : Rᵐᵒᵖ) ∈ X := ⟨w, hl, rfl⟩
    rw [hXD] at hwX
    rw [Submodule.mem_bot]
    exact (Submodule.Quotient.mk_eq_zero _).2 hwX
  · -- `H̃ J = 0`
    rintro _ ⟨v, hv, rfl⟩ j _
    rw [← map_smul]
    have : op j • v = 0 := by
      apply Subtype.ext
      show op j * (v : Rᵐᵒᵖ) = 0
      apply unop_injective
      rw [unop_mul, unop_op, unop_zero]
      exact hHJ _ (mem_opIdeal.mp hv) j ‹_›
    rw [this, map_zero]
  · -- (iii)
    let JR := Ring.jacobson Rᵐᵒᵖ
    have claim : ∀ n : ℕ, ∀ x ∈ J ^ (n + 1), ∀ hx : op x ∈ K,
        π ⟨op x, hx⟩ ∈ JR ^ n • (⊤ : Submodule Rᵐᵒᵖ W) := by
      intro n
      induction n with
      | zero =>
        intro x _ hx
        rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul]
        exact Submodule.mem_top
      | succ n ih =>
        intro x hx
        have hx' : x ∈ J ^ (n + 1) * J := by
          rw [← Submodule.pow_succ]
          exact hx
        let C : R → Prop := fun x => ∃ hx : op x ∈ K,
          π ⟨op x, hx⟩ ∈ JR ^ (n + 1) • (⊤ : Submodule Rᵐᵒᵖ W)
        have hC : C x := by
          refine Submodule.mul_induction_on hx' ?_ ?_
          · intro a ha b hb
            have haK : op a ∈ K := mem_opIdeal.2 (by
              rw [unop_op]; exact Ideal.pow_le_self n.succ_ne_zero ha)
            have habK : op (a * b) ∈ K := mem_opIdeal.2 (by
              rw [unop_op]; exact Ideal.mul_mem_right b J (Ideal.pow_le_self n.succ_ne_zero ha))
            refine ⟨habK, ?_⟩
            have heq : (⟨op (a * b), habK⟩ : K) = op b • (⟨op a, haK⟩ : K) := by
              apply Subtype.ext
              simp [op_mul]
            rw [heq, map_smul, Ideal.IsTwoSided.pow_succ, Submodule.mul_smul]
            exact Submodule.smul_mem_smul (op_mem_jacobson hb) (ih a ha haK)
          · rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
            have hxy : op (x + y) ∈ K := by rw [op_add]; exact K.add_mem hx hy
            refine ⟨hxy, ?_⟩
            have heq : (⟨op (x + y), hxy⟩ : K) = ⟨op x, hx⟩ + ⟨op y, hy⟩ := by
              apply Subtype.ext
              simp [op_add]
            rw [heq, map_add]
            exact add_mem hx' hy'
        intro hxK
        obtain ⟨_, hmem⟩ := hC
        exact hmem
    intro n
    rintro _ ⟨v, hv, rfl⟩
    have hvH : (v : Rᵐᵒᵖ).unop ∈ H := mem_opIdeal.mp hv
    have := claim n _ (hHn (n + 1) hvH) (by rw [op_unop]; exact v.2)
    have hv' : (⟨op (v : Rᵐᵒᵖ).unop, by rw [op_unop]; exact v.2⟩ : K) = v :=
      Subtype.ext (op_unop _)
    rw [hv'] at this
    exact this
  · -- `H̃ ≠ 0`
    obtain ⟨h, hh, hh0⟩ := (Submodule.ne_bot_iff H).1 hH
    rw [Submodule.ne_bot_iff]
    have hK : op h ∈ K := mem_opIdeal.2 (by rw [unop_op]; exact hHJ1 hh)
    refine ⟨π ⟨op h, hK⟩, ⟨⟨op h, hK⟩,
      show op h ∈ opIdeal H from mem_opIdeal.2 (by rw [unop_op]; exact hh), rfl⟩, ?_⟩
    intro h0
    have hD : op h ∈ D := (Submodule.Quotient.mk_eq_zero (D.comap K.subtype)).1 h0
    have : op h ∈ D ⊓ opIdeal H := ⟨hD, mem_opIdeal.2 (by rw [unop_op]; exact hh)⟩
    rw [hDH, Submodule.mem_bot] at this
    exact hh0 (op_injective (by simpa using this))

omit [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] in
variable (H) in
/-- **(MJC¹_sp) for `R̄ = R ⧸ H`**, stated with right `R`-modules killed by `H`: every finitely
generated right module `W` with `W H = 0` and `Kdim W < 2` (i.e. `≤ 1`) has `⋂ₙ W Jⁿ = 0`. -/
def MJC1Quot : Prop :=
  ∀ (W : Type u) [AddCommGroup W] [Module Rᵐᵒᵖ W], Module.Finite Rᵐᵒᵖ W →
    (∀ h ∈ H, ∀ w : W, op h • w = 0) → kdim Rᵐᵒᵖ W < 2 →
      ⨅ n : ℕ, Ring.jacobson Rᵐᵒᵖ ^ n • (⊤ : Submodule Rᵐᵒᵖ W) = ⊥

/-- **Theorem `thm:kdim2`, "hence"**: under the hypotheses of `thm_kdim2`, `R̄` violates
(MJC¹_sp). Equivalently, (MJC¹_sp) implies that no minimal counterexample of right Krull
dimension `≤ 2` has `R̄` semiprime. -/
theorem not_MJC1Quot_of_kdim2 (hH : H ≠ ⊥) (hsp : IsSemiprimeTwoSided H)
    (hJC : jOmega (R ⧸ H) = ⊥) (hHn : ∀ n : ℕ, H ≤ Ring.jacobson R ^ n)
    (hJH : ∀ j ∈ Ring.jacobson R, ∀ h ∈ H, j * h = 0)
    (hHJ : ∀ h ∈ H, ∀ j ∈ Ring.jacobson R, h * j = 0) (hd2 : rK R ≤ 2) : ¬ MJC1Quot H := by
  intro hM
  obtain ⟨d, -, -, D, -, -, -, -, hWH, hk, -, -, hiii, hne⟩ :=
    thm_kdim2 hH hsp hJC hHn hJH hHJ hd2
  have h0 := hM _ (Module.IsNoetherian.finite _ _) hWH hk
  apply hne
  rw [eq_bot_iff, ← h0]
  exact le_iInf hiii

end JacobsonConjecture
