/-
Copyright: see repository README.

# The heart is torsion-free (paper Prop. `prop:Htf`) and Goldie torsion (Lemma `lem:goldietors`)

* `RegMod P c`: `c` is regular modulo the two-sided ideal `P` (elementwise:
  `c x ∈ P ⇒ x ∈ P` and `x c ∈ P ⇒ x ∈ P`); `regMod_iff`: this is `c + P ∈ (R ⧸ P)⁰`.
* `exists_ore_regMod`: the left Ore condition of the semiprime noetherian ring `R ⧸ P`, lifted
  to `R`.
* `heart_torsionFree_of_lann`: the general form. Let `H ≠ 0` be a two-sided ideal contained in
  every nonzero two-sided ideal of a two-sided noetherian ring, and let `P` be a semiprime ideal
  with `P = l.ann(H)`. Then `H` is torsion-free as a left `R ⧸ P`-module.
* `lann_heart_torsionFree`, `rann_heart_torsionFree` (**Proposition `prop:Htf`**, torsion-free
  part, both sides): in a minimal counterexample, or for any heart `H` as above, `H` is a
  torsion-free left `R ⧸ P`-module (`P = l.ann H`) and a torsion-free right `R ⧸ Q`-module
  (`Q = r.ann H`). The right statement is obtained from the left one for `Rᵐᵒᵖ`.
  The Krull-dimension part of `prop:Htf` is `kdim_ideal_eq_lK` / `kdim_opIdeal_eq`
  (`KdimTools.lean`).
* `exists_smul_eq_zero_of_isEssential_torsion` (**Lemma `lem:goldietors`(a)**, for semiprime
  noetherian rings): a module with an essential torsion submodule is torsion.
-/
import Bounded
import HeartAnn

universe u

namespace JacobsonConjecture

open Submodule Function MulOpposite Ideal nonZeroDivisors

variable {R : Type u} [Ring R]

/-- `c` is **regular modulo `P`**. -/
def RegMod (P : Ideal R) (c : R) : Prop := ∀ x : R, (c * x ∈ P → x ∈ P) ∧ (x * c ∈ P → x ∈ P)

theorem regMod_iff {P : Ideal R} [P.IsTwoSided] {c : R} :
    RegMod P c ↔ Ideal.Quotient.mk P c ∈ (R ⧸ P)⁰ := by
  rw [mem_nonZeroDivisors_iff]
  constructor
  · intro h
    refine ⟨fun x' hx => ?_, fun x' hx => ?_⟩
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x'
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((h x).1 hx)
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x'
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((h x).2 hx)
  · rintro ⟨h1, h2⟩ x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have := h1 (Ideal.Quotient.mk P x) (by rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact hx)
      exact Ideal.Quotient.eq_zero_iff_mem.1 this
    · have := h2 (Ideal.Quotient.mk P x) (by rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact hx)
      exact Ideal.Quotient.eq_zero_iff_mem.1 this

theorem regMod_one (P : Ideal R) : RegMod P 1 := fun x => ⟨by simp, by simp⟩

theorem RegMod.mul {P : Ideal R} {a b : R} (ha : RegMod P a) (hb : RegMod P b) :
    RegMod P (a * b) := fun x =>
  ⟨fun h => (hb x).1 ((ha _).1 (by rwa [← mul_assoc])),
    fun h => (ha x).2 ((hb _).2 (by rwa [← mul_assoc] at h))⟩

/-- The left Ore condition modulo a semiprime ideal of a left noetherian ring. -/
theorem exists_ore_regMod [IsNoetherianRing R] {P : Ideal R} [P.IsTwoSided]
    (hP : IsSemiprimeTwoSided P) (r : R) {c : R} (hc : RegMod P c) :
    ∃ r' s' : R, RegMod P s' ∧ s' * r - r' * c ∈ P := by
  have : IsNoetherianRing (R ⧸ P) :=
    isNoetherianRing_of_surjective R (R ⧸ P) (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  obtain ⟨r'', s'', hs'', h⟩ :=
    exists_oreCondition (isSemiprimeRing_quotient hP) (Ideal.Quotient.mk P r) (regMod_iff.1 hc)
  obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective s''
  obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective r''
  refine ⟨r', s', regMod_iff.2 hs'', ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, h, sub_self]

section Heart

variable [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (H : Ideal R) [H.IsTwoSided]

/-- **The heart is torsion-free** (general form). Let `H ≠ 0` lie in every nonzero two-sided
ideal, and let `P` be a semiprime ideal equal to `l.ann(H)`. If `c` is regular modulo `P` and
`c h = 0` with `h ∈ H`, then `h = 0`. -/
theorem heart_torsionFree_of_lann (hH : H ≠ ⊥)
    (hmin : ∀ A : Ideal R, A.IsTwoSided → A ≠ ⊥ → H ≤ A) (P : Ideal R) [P.IsTwoSided]
    (hP : IsSemiprimeTwoSided P) (hPH : ∀ p ∈ P, ∀ h ∈ H, p * h = 0)
    (hlann : ∀ x : R, (∀ h ∈ H, x * h = 0) → x ∈ P) {c h : R} (hh : h ∈ H) (hc : RegMod P c)
    (hch : c * h = 0) : h = 0 := by
  classical
  -- the torsion part `t(H)` is a two-sided ideal
  let t : Ideal R :=
    { carrier := {x | x ∈ H ∧ ∃ d, RegMod P d ∧ d * x = 0}
      add_mem' := by
        rintro x y ⟨hx, d, hd, hdx⟩ ⟨hy, e, he, hey⟩
        obtain ⟨r', s', hs', hore⟩ := exists_ore_regMod hP d he
        refine ⟨H.add_mem hx hy, s' * d, hs'.mul hd, ?_⟩
        have h1 : (s' * d - r' * e) * y = 0 := hPH _ hore y hy
        rw [mul_add, mul_assoc, hdx, mul_zero, zero_add]
        calc s' * d * y = (s' * d - r' * e) * y + r' * (e * y) := by noncomm_ring
          _ = 0 := by rw [h1, hey, mul_zero, add_zero]
      zero_mem' := ⟨H.zero_mem, 1, regMod_one P, mul_zero 1⟩
      smul_mem' := by
        rintro a x ⟨hx, d, hd, hdx⟩
        obtain ⟨r', s', hs', hore⟩ := exists_ore_regMod hP a hd
        refine ⟨H.mul_mem_left a hx, s', hs', ?_⟩
        have h1 : (s' * a - r' * d) * x = 0 := hPH _ hore x hx
        rw [smul_eq_mul]
        calc s' * (a * x) = (s' * a - r' * d) * x + r' * (d * x) := by noncomm_ring
          _ = 0 := by rw [h1, hdx, mul_zero, add_zero] }
  have ht2 : t.IsTwoSided := ⟨fun b => by
    rintro ⟨hx, d, hd, hdx⟩
    exact ⟨IsTwoSided.mul_mem_of_left b hx, d, hd, by rw [← mul_assoc, hdx, zero_mul]⟩⟩
  have hht : h ∈ t := ⟨hh, c, hc, hch⟩
  by_cases ht0 : t = ⊥
  · rw [ht0, Submodule.mem_bot] at hht
    exact hht
  exfalso
  have hHt : H ≤ t := hmin t ht2 ht0
  -- a common regular killer of a finite right generating set of `H`
  obtain ⟨F, hFH, hspan⟩ := exists_finset_op_span (H : Set R)
  have hcommon : ∀ G : Finset R, (↑G : Set R) ⊆ H →
      ∃ e, RegMod P e ∧ ∀ f ∈ G, e * f = 0 := by
    intro G
    induction G using Finset.induction_on with
    | empty => exact fun _ => ⟨1, regMod_one P, by simp⟩
    | insert j G _ ih =>
      intro hG
      rw [Finset.coe_insert, Set.insert_subset_iff] at hG
      obtain ⟨e, he, heG⟩ := ih hG.2
      obtain ⟨-, d, hd, hdj⟩ := hHt hG.1
      obtain ⟨r', s', hs', hore⟩ := exists_ore_regMod hP d he
      refine ⟨s' * d, hs'.mul hd, fun f hf => ?_⟩
      rcases Finset.mem_insert.1 hf with rfl | hf
      · rw [mul_assoc, hdj, mul_zero]
      · have h1 : (s' * d - r' * e) * f = 0 := hPH _ hore f (hG.2 hf)
        calc s' * d * f = (s' * d - r' * e) * f + r' * (e * f) := by noncomm_ring
          _ = 0 := by rw [h1, heG f hf, mul_zero, add_zero]
  obtain ⟨e, he, heF⟩ := hcommon F hFH
  have heP : e ∈ P := hlann e fun h' hh' => mul_eq_zero_of_mem_span_op e heF (hspan h' hh')
  have h1P : (1 : R) ∈ P := (he 1).1 (by rwa [mul_one])
  apply hH
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  simpa using hPH 1 h1P x hx

/-- **Proposition `prop:Htf`, left half**: the heart `H` is torsion-free as a left
`R ⧸ P`-module, `P = l.ann(H)`. -/
theorem lann_heart_torsionFree (hH : H ≠ ⊥)
    (hmin : ∀ A : Ideal R, A.IsTwoSided → A ≠ ⊥ → H ≤ A) {c h : R} (hh : h ∈ H)
    (hc : RegMod (lann H) c) (hch : c * h = 0) : h = 0 :=
  heart_torsionFree_of_lann H hH hmin (lann H)
    (isPrimeTwoSided_lann_heart H hH hmin).isSemiprimeTwoSided (fun _ hp h hh => hp h hh)
    (fun _ hx => hx) hh hc hch

/-- **Proposition `prop:Htf`, right half**: the heart `H` is torsion-free as a right
`R ⧸ Q`-module, `Q = r.ann(H)`: if `c` is regular modulo `Q`, `h ∈ H` and `h c = 0`, then
`h = 0`. (Left half applied to `Rᵐᵒᵖ`.) -/
theorem rann_heart_torsionFree (hH : H ≠ ⊥)
    (hmin : ∀ A : Ideal R, A.IsTwoSided → A ≠ ⊥ → H ≤ A) {c h : R} (hh : h ∈ H)
    (hc : RegMod (rann H) c) (hhc : h * c = 0) : h = 0 := by
  let Q := rann H
  have hQ : IsSemiprimeTwoSided Q := (isPrimeTwoSided_rann_heart H hH hmin).isSemiprimeTwoSided
  have hQs := isSemiprimeTwoSided_iff.1 hQ
  have hQ' : IsSemiprimeTwoSided (opIdeal Q) := by
    rw [isSemiprimeTwoSided_iff]
    intro a ha
    rw [mem_opIdeal]
    refine hQs a.unop fun r => ?_
    have := mem_opIdeal.1 (ha (op r))
    simpa [mul_assoc] using this
  have hmin' : ∀ A : Ideal Rᵐᵒᵖ, A.IsTwoSided → A ≠ ⊥ → opIdeal H ≤ A := by
    intro A hA2 hA0 x hx
    have hle := hmin (unopIdeal A) inferInstance (unopIdeal_ne_bot hA0)
    have := hle (mem_opIdeal.1 hx)
    rwa [mem_unopIdeal, op_unop] at this
  have hPH : ∀ p ∈ opIdeal Q, ∀ h' ∈ opIdeal H, p * h' = 0 := by
    intro p hp h' hh'
    apply unop_injective
    simpa using mem_rann.1 (mem_opIdeal.1 hp) _ (mem_opIdeal.1 hh')
  have hlann : ∀ x : Rᵐᵒᵖ, (∀ h' ∈ opIdeal H, x * h' = 0) → x ∈ opIdeal Q := by
    intro x hx
    rw [mem_opIdeal]
    refine mem_rann.2 fun h' hh' => ?_
    have := hx (op h') (mem_opIdeal.2 hh')
    simpa using congrArg unop this
  have hc' : RegMod (opIdeal Q) (op c) := fun x => by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [mem_opIdeal] at hx ⊢
      exact (hc x.unop).2 (by simpa using hx)
    · rw [mem_opIdeal] at hx ⊢
      exact (hc x.unop).1 (by simpa using hx)
  have hh' : op h ∈ opIdeal H := mem_opIdeal.2 hh
  have hch' : op c * op h = 0 := by rw [← op_mul, hhc, op_zero]
  have := heart_torsionFree_of_lann (opIdeal H) (opIdeal_ne_bot hH) hmin' (opIdeal Q) hQ' hPH
    hlann (c := op c) (h := op h) hh' hc' hch'
  exact op_injective (by simpa using this)

end Heart

/-! ### Lemma `lem:goldietors`(a) -/

/-- **Lemma `lem:goldietors`(a)** (stated for semiprime left noetherian rings; the paper states it
for prime ones): if a module `X` has an essential submodule `N` all of whose elements are torsion
(killed by a regular element), then `X` is torsion. -/
theorem exists_smul_eq_zero_of_isEssential_torsion {B : Type*} [Ring B] [IsNoetherianRing B]
    (hB : IsSemiprimeRing B) {X : Type*} [AddCommGroup X] [Module B X] {N : Submodule B X}
    (hN : IsEssential N) (htor : ∀ n ∈ N, ∃ c ∈ B⁰, c • n = 0) (x : X) :
    ∃ c ∈ B⁰, c • x = 0 := by
  obtain ⟨c, hcL, hc⟩ :=
    exists_mem_nonZeroDivisors_of_isEssential hB (hN.comap (LinearMap.toSpanSingleton B X x))
  have hcx : c • x ∈ N := by simpa using hcL
  obtain ⟨d, hd, hdcx⟩ := htor _ hcx
  exact ⟨d * c, mul_mem hd hc, by rw [mul_smul, hdcx]⟩

end JacobsonConjecture
