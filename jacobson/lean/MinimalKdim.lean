/-
Copyright: see repository README.

# Minimal counterexamples: annihilator lemmas, the stable annihilator ideal, and the Krull
# dimension drop (paper §§3, 6)

* `rK_lt_of_surjective_of_mem_ker`: for a surjective ring map `f : A → B` killing some `c` with
  `r.ann(c) = 0`, `rK B < rK A` (Lemma `lem:drop` for factor rings).
* `inf_span_eq_zero_of_rann`, `mul_eq_zero_iff_mem_of_rann` (**Lemma `lem:Hcr`**, with
  `c ∈ X`, `X H = 0`; this covers `c ∈ J` and, as remarked after the lemma, `c ∈ P`), and the
  mirror `inf_span_eq_zero_of_lann`, `mul_eq_zero_iff_mem_of_lann`.
* `mem_iff_forall_mul_eq_zero_of_regular` (**Proposition `prop:semiprimeRb`(c)**, left half):
  if `d ∈ P` is regular modulo `H` on the left, then `r.ann_R(P) = H`.
  (**`prop:semiprimeRb`(d)** is `inf_span_eq_zero_of_rann` with `c = d ∈ P`.)
* `rK_quotient_lt_of_regular` (**Proposition `prop:semiprimeRb`(e)**, in the form
  `rK(R/Q) < rK(R̄)` and `rK(H_R) < rK(R̄)`): if `H ⊆ Q` and `Q` contains `c` with
  `r.ann_{R̄}(c̄) = 0`, then `rK (R ⧸ Q) < rK (R ⧸ H)`; with `Q = r.ann H`, also
  `Kdim (H_R) < rK (R ⧸ H)` (`kdim_heart_lt_of_regular`). The paper's `rK(R̄) ≤ 2 ⇒ ≤ 1`
  is this strict inequality.
* `stableAnn_rann_pow` (**Proposition `prop:stableann`(d)**): for the stable annihilator ideal
  `A` (`annChain`, `exists_stable_annChain` in `Witness.lean`, which are (a), (b)),
  `Jʲ y ⊆ A ⇒ y ∈ A` for all `j`.
* `exists_mem_jacobson_regular_of_stableAnn` (**Proposition `prop:stableann`(e)**): if
  `B' = R ⧸ A` is semiprime (and `R` left noetherian), the image of `J` contains an element
  regular in `B'`.
-/
import KdimTools
import SemiprimeKdim
import Bounded
import Witness

universe u

namespace JacobsonConjecture

open Deviation Submodule Function MulOpposite Ideal nonZeroDivisors

/-! ### The drop lemma for factor rings -/

theorem rK_lt_of_surjective_of_mem_ker {A B : Type u} [Ring A] [Ring B] [Nontrivial A]
    [IsNoetherianRing Aᵐᵒᵖ] (f : A →+* B) (hf : Surjective f) {c : A} (hc : f c = 0)
    (hreg : ∀ x : A, c * x = 0 → x = 0) : rK B < rK A := by
  rw [rK_eq_kdim_quotient_ker f hf]
  refine lt_of_le_of_lt ?_ (rK_quotient_span_lt c hreg)
  rw [kdim_quotient, kdim_quotient]
  refine dev_mono_interval ?_ le_top le_rfl
  rw [Submodule.span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.op_apply_apply, unop_op, hc,
    op_zero]

variable {R : Type u} [Ring R]

/-! ### Lemma `lem:Hcr` -/

section Hcr

variable (H : Ideal R)

/-- **Lemma `lem:Hcr`** (`H ∩ cR = 0`): if `c H = 0` (e.g. `c ∈ J` with `J H = 0`, or `c ∈ P`) and
`c̄` has zero right annihilator in `R ⧸ H` (`c r ∈ H ⇒ r ∈ H`), then `c r ∈ H ⇒ c r = 0`. -/
theorem inf_span_eq_zero_of_rann {c : R} (hcH : ∀ h ∈ H, c * h = 0)
    (hreg : ∀ r : R, c * r ∈ H → r ∈ H) {r : R} (hr : c * r ∈ H) : c * r = 0 :=
  hcH r (hreg r hr)

/-- **Lemma `lem:Hcr`** (`r.ann_R(c) = H`). -/
theorem mul_eq_zero_iff_mem_of_rann {c : R} (hcH : ∀ h ∈ H, c * h = 0)
    (hreg : ∀ r : R, c * r ∈ H → r ∈ H) (r : R) : c * r = 0 ↔ r ∈ H :=
  ⟨fun h => hreg r (h ▸ H.zero_mem), hcH r⟩

/-- **Lemma `lem:Hcr`**, mirror (`H ∩ Rc = 0`). -/
theorem inf_span_eq_zero_of_lann {c : R} (hHc : ∀ h ∈ H, h * c = 0)
    (hreg : ∀ r : R, r * c ∈ H → r ∈ H) {r : R} (hr : r * c ∈ H) : r * c = 0 :=
  hHc r (hreg r hr)

/-- **Lemma `lem:Hcr`**, mirror (`l.ann_R(c) = H`). -/
theorem mul_eq_zero_iff_mem_of_lann {c : R} (hHc : ∀ h ∈ H, h * c = 0)
    (hreg : ∀ r : R, r * c ∈ H → r ∈ H) (r : R) : r * c = 0 ↔ r ∈ H :=
  ⟨fun h => hreg r (h ▸ H.zero_mem), hHc r⟩

/-- **Proposition `prop:semiprimeRb`(c)**, left half: if `P H = 0` and `P` contains `d` with
`d x ∈ H ⇒ x ∈ H`, then `r.ann_R(P) = H`. -/
theorem mem_iff_forall_mul_eq_zero_of_regular (P : Ideal R) (hPH : ∀ p ∈ P, ∀ h ∈ H, p * h = 0)
    {d : R} (hdP : d ∈ P) (hreg : ∀ x : R, d * x ∈ H → x ∈ H) (x : R) :
    (∀ p ∈ P, p * x = 0) ↔ x ∈ H :=
  ⟨fun h => hreg x (by rw [h d hdP]; exact H.zero_mem), fun hx p hp => hPH p hp x hx⟩

end Hcr

/-! ### Proposition `prop:semiprimeRb`(e) -/

section Drop

variable [IsNoetherianRing Rᵐᵒᵖ] (H Q : Ideal R) [H.IsTwoSided] [Q.IsTwoSided]

/-- **Proposition `prop:semiprimeRb`(e)**, core: if `H ⊆ Q`, `H ≠ R`, and `Q` contains `c` whose
image in `R ⧸ H` has zero right annihilator, then `rK (R ⧸ Q) < rK (R ⧸ H)`. -/
theorem rK_quotient_lt_of_regular (hHQ : H ≤ Q) (hH : H ≠ ⊤) {c : R} (hcQ : c ∈ Q)
    (hreg : ∀ x : R, c * x ∈ H → x ∈ H) : rK (R ⧸ Q) < rK (R ⧸ H) := by
  have : Nontrivial (R ⧸ H) := nontrivial_quotient hH
  have : IsNoetherianRing (R ⧸ H)ᵐᵒᵖ := isNoetherianRing_quotient_op_of H
  have hsurj : Surjective (Ideal.Quotient.factor hHQ) := by
    intro z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Ideal.Quotient.mk H w, Ideal.Quotient.factor_mk hHQ w⟩
  refine rK_lt_of_surjective_of_mem_ker (Ideal.Quotient.factor hHQ) hsurj
    (c := Ideal.Quotient.mk H c) ?_ ?_
  · rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hcQ
  · intro x' hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x'
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hreg x hx)

/-- **Proposition `prop:semiprimeRb`(e)**, heart part: with `Q = r.ann H`, `rK(H_R) < rK(R̄)`. -/
theorem kdim_heart_lt_of_regular [IsNoetherianRing R] (hH : H ≠ ⊤) {c : R} (hcQ : c ∈ rann H)
    (hHQ : H ≤ rann H) (hreg : ∀ x : R, c * x ∈ H → x ∈ H) :
    kdim Rᵐᵒᵖ (opIdeal H) < rK (R ⧸ H) := by
  rw [kdim_opIdeal_eq]
  exact rK_quotient_lt_of_regular H (rann H) hHQ hH hcQ hreg

end Drop

/-! ### Proposition `prop:stableann`(d), (e) -/

section StableAnn

/-- **Proposition `prop:stableann`(d)**: if `A` is a two-sided ideal with `J y ⊆ A ⇒ y ∈ A`
(the stable annihilator ideal `annChain J H m` of `exists_stable_annChain`), then
`Jʲ y ⊆ A ⇒ y ∈ A` for every `j`, i.e. `r.ann_{R/A}(J'ʲ) = 0`. -/
theorem stableAnn_rann_pow (A : Ideal R)
    (hA : ∀ y : R, (∀ x ∈ Ring.jacobson R, x * y ∈ A) → y ∈ A) :
    ∀ (j : ℕ) (y : R), (∀ x ∈ Ring.jacobson R ^ j, x * y ∈ A) → y ∈ A := by
  intro j
  induction j with
  | zero =>
    intro y hy
    simpa using hy 1 (by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
  | succ j ih =>
    intro y hy
    refine ih y fun x hx => hA _ fun x' hx' => ?_
    rw [← mul_assoc]
    refine hy _ ?_
    rw [Ideal.IsTwoSided.pow_succ]
    exact Ideal.mul_mem_mul hx' hx

/-- **Proposition `prop:stableann`(e)**: if `A` is as in (d) and `B' = R ⧸ A` is semiprime, the
image of `J` contains an element regular in `B'`. -/
theorem exists_mem_jacobson_regular_of_stableAnn [IsNoetherianRing R] (A : Ideal R) [A.IsTwoSided]
    (hA : ∀ y : R, (∀ x ∈ Ring.jacobson R, x * y ∈ A) → y ∈ A)
    (hsp : IsSemiprimeRing (R ⧸ A)) :
    ∃ c ∈ Ring.jacobson R, Ideal.Quotient.mk A c ∈ (R ⧸ A)⁰ := by
  have : IsNoetherianRing (R ⧸ A) := isNoetherianRing_quotient_of A
  have : RingHomSurjective (Ideal.Quotient.mk A) := ⟨Ideal.Quotient.mk_surjective⟩
  let J' : Ideal (R ⧸ A) := Ideal.map (Ideal.Quotient.mk A) (Ring.jacobson R)
  have hrann : rann J' = ⊥ := by
    rw [eq_bot_iff]
    intro y' hy'
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
    rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    refine hA y fun x hx => ?_
    have := mem_rann.1 hy' _ (Ideal.mem_map_of_mem _ hx)
    rwa [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at this
  obtain ⟨c', hc'J, hc'⟩ := hsp.exists_mem_nonZeroDivisors_of_rann_eq_bot hrann
  obtain ⟨c, hc, rfl⟩ :=
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hc'J
  exact ⟨c, hc, hc'⟩

end StableAnn

end JacobsonConjecture
