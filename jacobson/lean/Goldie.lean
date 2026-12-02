/-
Copyright: see repository README.

# Goldie's theorem (semiprime noetherian rings)

Conventions as in `Singular.lean`: the theory is developed for **left** ideals (`Ideal R`) of a
left noetherian ring (`[IsNoetherianRing R]`); "regular" means `c ∈ R⁰` (Mathlib's
`nonZeroDivisors`, which is two-sided: neither a left nor a right zero divisor). Mathlib's
`OreLocalization` uses left fractions `s⁻¹ r`, so the left theory gives the classical *left*
quotient ring `R[R⁰⁻¹]`. The right-handed versions (right ideals = ideals of `Rᵐᵒᵖ`, right
noetherian = `[IsNoetherianRing Rᵐᵒᵖ]`, right fractions `r s⁻¹`) are in the last section.

Main results (left forms; `hR : IsSemiprimeRing R`, `[IsNoetherianRing R]`):
* `mem_nonZeroDivisors_iff_forall_mul_eq_zero`: `c` is regular iff `l(c) = 0`.
* **Goldie's key lemma** `isEssential_iff_exists_mem_nonZeroDivisors`: a left ideal is essential
  iff it contains a regular element (`exists_mem_nonZeroDivisors_of_isEssential`,
  `isEssential_of_mem_nonZeroDivisors`; the latter needs only left noetherian).
* `exists_oreCondition`, `nonempty_oreSet`: the regular elements form a left Ore set; instance
  `oreSetNonZeroDivisors` under `[Fact (IsSemiprimeRing R)] [IsNoetherianRing R]`.
* **Goldie's theorem** `isSemisimpleRing_oreLocalization`: `R[R⁰⁻¹]` is semisimple (hence
  artinian, `isArtinianRing_oreLocalization`); `toQuot_injective`, `isUnit_toQuot`,
  `exists_toQuot_mul_eq` describe `R ⊆ R[R⁰⁻¹]` as a classical quotient ring.
* `IsPrimeRing.exists_mem_nonZeroDivisors`: a nonzero two-sided ideal of a prime left noetherian
  ring contains a regular element.
* `IsSemiprimeRing.exists_mem_nonZeroDivisors_of_rann_eq_bot` / `..._of_leftAnn_eq_bot`: a
  two-sided ideal with zero right (equivalently left) annihilator contains a regular element.
* `isSimpleRing_oreLocalization`: for a prime left noetherian ring `R[R⁰⁻¹]` is simple artinian.

Right forms (`[IsNoetherianRing Rᵐᵒᵖ]`): `exists_op_mem_of_isEssential_right`,
`isEssential_right_of_op_mem`, `exists_rightOreCondition`,
`IsPrimeRing.exists_mem_nonZeroDivisors_right`,
`IsSemiprimeRing.exists_mem_nonZeroDivisors_right_of_leftAnn_eq_bot` (and `_of_rann_eq_bot`),
the right classical quotient ring `RightQuotientRing R = (Rᵐᵒᵖ[Rᵐᵒᵖ⁰⁻¹])ᵐᵒᵖ` with
`toRightQuot : R →+* RightQuotientRing R` (`toRightQuot_injective`, `isUnit_toRightQuot`,
`exists_mul_toRightQuot_eq` : every element is `r s⁻¹`), `isSemisimpleRing_rightQuotientRing`,
`isSimpleRing_rightQuotientRing`.
-/
import Singular
import Reductions
import Mathlib.RingTheory.OreLocalization.Ring
import Mathlib.RingTheory.OreLocalization.OreSet
import Mathlib.RingTheory.OreLocalization.NonZeroDivisors
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.TwoSidedIdeal.Operations

namespace JacobsonConjecture

open Ideal Submodule nonZeroDivisors OreLocalization

variable {R : Type*} [Ring R]

section Key

/-- Every nonzero left ideal `L` of a semiprime left noetherian ring contains `b ≠ 0` with
`l(b) ∩ R b = 0`. -/
theorem exists_mem_disjoint_leftAnn_span (hR : IsSemiprimeRing R) [IsNoetherianRing R]
    {L : Ideal R} (hL : L ≠ ⊥) :
    ∃ b ∈ L, b ≠ 0 ∧ Disjoint (leftAnn ({b} : Set R)) (span R ({b} : Set R)) := by
  have : ∃ a ∈ L, ¬IsNilpotent a := by
    by_contra h
    push Not at h
    exact hL (hR.eq_bot_of_isNil h)
  obtain ⟨a, haL, ha⟩ := this
  obtain ⟨n, hn⟩ := exists_leftAnn_pow_eq a
  refine ⟨a ^ (n + 1), ?_, fun h => ha ⟨n + 1, h⟩,
    disjoint_leftAnn_span_pow hn (n + 1) (Nat.le_succ n)⟩
  rw [pow_succ]
  exact L.mul_mem_left _ haL

/-- **Goldie's key lemma (right regular form)**: an essential left ideal of a semiprime left
noetherian ring contains an element `c` with `l(c) = 0`. -/
theorem exists_mem_forall_mul_eq_zero_of_isEssential (hR : IsSemiprimeRing R)
    [IsNoetherianRing R] {E : Ideal R} (hE : IsEssential E) :
    ∃ c ∈ E, ∀ y : R, y * c = 0 → y = 0 := by
  -- invariant: `S = ⊕ R bᵢ ≤ E`, `A = ⋂ l(bᵢ)`, `c = ∑ bᵢ`
  let P : Ideal R → Prop := fun S => ∃ A : Ideal R, ∃ c ∈ S,
    S ≤ E ∧ Disjoint S A ∧ ∀ x : R, x * c = 0 → x ∈ A
  obtain ⟨S, ⟨A, c, hcS, hSE, hdis, hlc⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R) {S | P S}
      ⟨⊥, ⊤, 0, Submodule.zero_mem _, bot_le, disjoint_bot_left, fun _ _ => Submodule.mem_top⟩
  have hAE : A ⊓ E = ⊥ := by
    by_contra hne
    obtain ⟨b, hb, hb0, hbd⟩ := exists_mem_disjoint_leftAnn_span hR hne
    have hbA := (Submodule.mem_inf.mp hb).1
    have hbE := (Submodule.mem_inf.mp hb).2
    have hbS : b ∉ S := fun h => hb0 (Submodule.disjoint_def.mp hdis b h hbA)
    refine hmax (S ⊔ span R {b}) ⟨A ⊓ leftAnn {b}, c + b, ?_, ?_, ?_, ?_⟩ ?_
    · exact Submodule.add_mem _ (Submodule.mem_sup_left hcS)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))
    · exact sup_le hSE ((Submodule.span_singleton_le_iff_mem _ _).mpr hbE)
    · rw [Submodule.disjoint_def]
      intro z hz hz'
      obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ht
      have hzA := (Submodule.mem_inf.mp hz').1
      have hzb := (Submodule.mem_inf.mp hz').2
      have hrb : r • b ∈ A := A.smul_mem r hbA
      have hsA : s ∈ A := by simpa using A.sub_mem hzA hrb
      have hs0 : s = 0 := Submodule.disjoint_def.mp hdis s hs hsA
      subst hs0
      rw [zero_add] at hzb ⊢
      exact Submodule.disjoint_def.mp hbd _ hzb
        (Submodule.smul_mem _ r (Submodule.mem_span_singleton_self b))
    · intro x hx
      rw [mul_add] at hx
      have hxc : x * c ∈ S := Ideal.mul_mem_left _ x hcS
      have hxb : x * b ∈ A := Ideal.mul_mem_left _ x hbA
      have hxcA : x * c ∈ A := by
        rw [eq_neg_of_add_eq_zero_left hx]
        exact A.neg_mem hxb
      have hxc0 := Submodule.disjoint_def.mp hdis _ hxc hxcA
      refine Submodule.mem_inf.mpr ⟨hlc x hxc0, ?_⟩
      rw [mem_leftAnn_singleton]
      rwa [hxc0, zero_add] at hx
    · exact lt_of_le_of_ne le_sup_left fun h =>
        hbS (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))
  have hA : A = ⊥ := hE.eq_bot_of_disjoint (by rw [disjoint_iff, inf_comm, hAE])
  refine ⟨c, hSE hcS, fun y hy => ?_⟩
  have := hlc y hy
  rwa [hA, Submodule.mem_bot] at this

/-- In a semiprime left noetherian ring, `l(c) = 0` forces `c` to be regular. -/
theorem mem_nonZeroDivisors_of_forall_mul_eq_zero (hR : IsSemiprimeRing R) [IsNoetherianRing R]
    {c : R} (hc : ∀ y : R, y * c = 0 → y = 0) : c ∈ R⁰ := by
  refine mem_nonZeroDivisors_iff.mpr ⟨fun x hx => ?_, hc⟩
  refine hR.eq_zero_of_isEssential_leftAnn ((isEssential_span_singleton hc).mono ?_)
  intro z hz
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [mem_leftAnn_singleton, smul_eq_mul, mul_assoc, hx, mul_zero]

/-- In a semiprime left noetherian ring, `c` is regular iff `l(c) = 0`. -/
theorem mem_nonZeroDivisors_iff_forall_mul_eq_zero (hR : IsSemiprimeRing R)
    [IsNoetherianRing R] {c : R} : c ∈ R⁰ ↔ ∀ y : R, y * c = 0 → y = 0 :=
  ⟨fun h => (mem_nonZeroDivisors_iff.mp h).2, mem_nonZeroDivisors_of_forall_mul_eq_zero hR⟩

/-- **Goldie's key lemma**: every essential left ideal of a semiprime left noetherian ring
contains a regular element. -/
theorem exists_mem_nonZeroDivisors_of_isEssential (hR : IsSemiprimeRing R) [IsNoetherianRing R]
    {E : Ideal R} (hE : IsEssential E) : ∃ c ∈ E, c ∈ R⁰ := by
  obtain ⟨c, hcE, hc⟩ := exists_mem_forall_mul_eq_zero_of_isEssential hR hE
  exact ⟨c, hcE, mem_nonZeroDivisors_of_forall_mul_eq_zero hR hc⟩

/-- Conversely (any left noetherian ring), a left ideal containing a regular element is
essential. -/
theorem isEssential_of_mem_nonZeroDivisors [IsNoetherianRing R] {E : Ideal R} {c : R}
    (hcE : c ∈ E) (hc : c ∈ R⁰) : IsEssential E :=
  (isEssential_span_singleton (mem_nonZeroDivisors_iff.mp hc).2).mono
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hcE)

theorem isEssential_iff_exists_mem_nonZeroDivisors (hR : IsSemiprimeRing R) [IsNoetherianRing R]
    {E : Ideal R} : IsEssential E ↔ ∃ c ∈ E, c ∈ R⁰ :=
  ⟨exists_mem_nonZeroDivisors_of_isEssential hR, fun ⟨_, hcE, hc⟩ =>
    isEssential_of_mem_nonZeroDivisors hcE hc⟩

end Key

section Ore

/-- **Left Ore condition** for the regular elements of a semiprime left noetherian ring:
`R s ∩ R r` contains `s' r` with `s'` regular, i.e. `s' r = r' s`. -/
theorem exists_oreCondition (hR : IsSemiprimeRing R) [IsNoetherianRing R] (r : R) {s : R}
    (hs : s ∈ R⁰) : ∃ r' : R, ∃ s' ∈ R⁰, s' * r = r' * s := by
  have hE : IsEssential (Submodule.comap (LinearMap.toSpanSingleton R R r)
      (span R ({s} : Set R))) :=
    (isEssential_span_singleton (mem_nonZeroDivisors_iff.mp hs).2).comap _
  obtain ⟨s', hs'E, hs'⟩ := exists_mem_nonZeroDivisors_of_isEssential hR hE
  rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, Submodule.mem_span_singleton] at hs'E
  obtain ⟨r', hr'⟩ := hs'E
  exact ⟨r', s', hs', by simpa [smul_eq_mul] using hr'.symm⟩

/-- The regular elements of a semiprime left noetherian ring form a (left) Ore set. -/
theorem nonempty_oreSet (hR : IsSemiprimeRing R) [IsNoetherianRing R] : Nonempty (OreSet R⁰) :=
  nonempty_oreSet_iff.mpr
    ⟨fun r₁ r₂ s h => ⟨1, by
      have := (mem_nonZeroDivisors_iff.mp s.2).2 (r₁ - r₂) (by rw [sub_mul, h, sub_self])
      rw [sub_eq_zero.mp this]⟩,
    fun r s => by
      obtain ⟨r', s', hs', h⟩ := exists_oreCondition hR r s.2
      exact ⟨r', ⟨s', hs'⟩, h⟩⟩

instance [h : Fact (IsPrimeRing R)] : Fact (IsSemiprimeRing R) := ⟨h.out.isSemiprimeRing⟩

/-- The Ore set structure on the regular elements of a semiprime left noetherian ring. -/
noncomputable instance oreSetNonZeroDivisors [Fact (IsSemiprimeRing R)] [IsNoetherianRing R] :
    OreSet R⁰ :=
  Classical.choice (nonempty_oreSet Fact.out)

end Ore

/-- A module whose only essential submodule is `⊤` is semisimple. -/
theorem isSemisimpleModule_of_forall_isEssential {A M : Type*} [Ring A] [AddCommGroup M]
    [Module A M] (h : ∀ E : Submodule A M, IsEssential E → E = ⊤) : IsSemisimpleModule A M :=
  (isSemisimpleModule_iff A M).mpr
    ⟨fun N => by
      obtain ⟨K, hd, he⟩ := exists_disjoint_isEssential_sup N
      exact ⟨K, ⟨hd, codisjoint_iff.mpr (h _ he)⟩⟩⟩

section Quotient

variable [Fact (IsSemiprimeRing R)] [IsNoetherianRing R]

variable (R) in
/-- The embedding of `R` into its classical left quotient ring `R[R⁰⁻¹]`. -/
noncomputable abbrev toQuot : R →+* R[R⁰⁻¹] := numeratorRingHom

theorem toQuot_apply (r : R) : toQuot R r = r /ₒ (1 : R⁰) := rfl

theorem toQuot_injective : Function.Injective (toQuot R) := fun _ _ h =>
  numeratorHom_inj (S := R⁰) (fun _ hx => (mem_nonZeroDivisors_iff'.mp hx).1) h

/-- Regular elements become units in the quotient ring. -/
theorem isUnit_toQuot {s : R} (hs : s ∈ R⁰) : IsUnit (toQuot R s) :=
  numerator_isUnit (⟨s, hs⟩ : R⁰)

/-- Every element of `R[R⁰⁻¹]` is a left fraction `s⁻¹ r`: `s q = r`. -/
theorem exists_toQuot_mul_eq (q : R[R⁰⁻¹]) :
    ∃ r : R, ∃ s ∈ R⁰, toQuot R s * q = toQuot R r := by
  induction q using OreLocalization.ind with
  | c r s =>
    refine ⟨r, s, s.2, ?_⟩
    show ((s : R) /ₒ (1 : R⁰)) * (r /ₒ s) = r /ₒ (1 : R⁰)
    exact OreLocalization.mul_cancel

/-- **Goldie's theorem**: the classical left quotient ring of a semiprime left noetherian ring is
semisimple (artinian). -/
theorem isSemisimpleRing_oreLocalization : IsSemisimpleRing R[R⁰⁻¹] := by
  have hR : IsSemiprimeRing R := Fact.out
  apply isSemisimpleModule_of_forall_isEssential
  intro E hE
  let E' : Ideal R := Ideal.comap (toQuot R) E
  have hE' : IsEssential E' := by
    rw [isEssential_iff_exists_smul] at hE ⊢
    intro x hx
    have hx' : toQuot R x ≠ 0 := fun h => hx (toQuot_injective (by rw [h, map_zero]))
    obtain ⟨q, hqE, hq0⟩ := hE _ hx'
    obtain ⟨r, s, hs, hrs⟩ := exists_toQuot_mul_eq q
    refine ⟨r, ?_, ?_⟩
    · rw [Ideal.mem_comap, smul_eq_mul, map_mul, ← hrs, mul_assoc]
      exact Ideal.mul_mem_left _ _ hqE
    · intro h0
      apply hq0
      have : toQuot R s * (q • toQuot R x) = 0 := by
        rw [smul_eq_mul, ← mul_assoc, hrs, ← map_mul, ← smul_eq_mul, h0, map_zero]
      exact (isUnit_toQuot hs).mul_right_eq_zero.mp this
  obtain ⟨c, hcE, hc⟩ := exists_mem_nonZeroDivisors_of_isEssential hR hE'
  exact Ideal.eq_top_of_isUnit_mem E hcE (isUnit_toQuot hc)

instance : IsSemisimpleRing R[R⁰⁻¹] := isSemisimpleRing_oreLocalization

theorem isArtinianRing_oreLocalization : IsArtinianRing R[R⁰⁻¹] := inferInstance

end Quotient

section TwoSided

/-- In a prime ring, a nonzero two-sided ideal is essential as a left ideal. -/
theorem IsPrimeRing.isEssential_of_ne_bot (hP : IsPrimeRing R) {I : Ideal R} [I.IsTwoSided]
    (hI : I ≠ ⊥) : IsEssential I := by
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  intro L hL
  refine (Submodule.eq_bot_iff _).mpr fun b hb => ?_
  have : ∀ r, a * r * b = 0 := fun r =>
    Submodule.disjoint_def.mp hL _ (Ideal.mul_mem_right b I (Ideal.mul_mem_right r I haI))
      (Ideal.mul_mem_left _ _ hb)
  exact ((isPrimeRing_iff.mp hP).2 a b this).resolve_left ha0

/-- A nonzero two-sided ideal of a prime left noetherian ring contains a regular element. -/
theorem IsPrimeRing.exists_mem_nonZeroDivisors (hP : IsPrimeRing R) [IsNoetherianRing R]
    {I : Ideal R} [I.IsTwoSided] (hI : I ≠ ⊥) : ∃ c ∈ I, c ∈ R⁰ :=
  exists_mem_nonZeroDivisors_of_isEssential hP.isSemiprimeRing (hP.isEssential_of_ne_bot hI)

/-- A two-sided ideal with zero right annihilator is essential as a left ideal. -/
theorem isEssential_of_rann_eq_bot {I : Ideal R} [I.IsTwoSided]
    (h : ∀ x : R, (∀ a ∈ I, a * x = 0) → x = 0) : IsEssential I := fun _L hL =>
  (Submodule.eq_bot_iff _).mpr fun b hb => h b fun a ha =>
    Submodule.disjoint_def.mp hL _ (Ideal.mul_mem_right b I ha) (Ideal.mul_mem_left _ a hb)

/-- In a semiprime left noetherian ring, a two-sided ideal with zero right annihilator contains
a regular element. -/
theorem IsSemiprimeRing.exists_mem_nonZeroDivisors_of_rann_eq_bot (hR : IsSemiprimeRing R)
    [IsNoetherianRing R] {I : Ideal R} [I.IsTwoSided] (h : rann I = ⊥) : ∃ c ∈ I, c ∈ R⁰ :=
  exists_mem_nonZeroDivisors_of_isEssential hR <| isEssential_of_rann_eq_bot fun x hx => by
    have : x ∈ rann I := mem_rann.mpr hx
    rwa [h, Submodule.mem_bot] at this

/-- In a semiprime left noetherian ring, a two-sided ideal with zero left annihilator contains a
regular element. -/
theorem IsSemiprimeRing.exists_mem_nonZeroDivisors_of_leftAnn_eq_bot (hR : IsSemiprimeRing R)
    [IsNoetherianRing R] {I : Ideal R} [I.IsTwoSided] (h : leftAnn (I : Set R) = ⊥) :
    ∃ c ∈ I, c ∈ R⁰ :=
  hR.exists_mem_nonZeroDivisors_of_rann_eq_bot (by rw [← hR.leftAnn_eq_rann, h])

/-- For a prime left noetherian ring, the classical left quotient ring is **simple** (and
artinian by `isArtinianRing_oreLocalization`). -/
theorem isSimpleRing_oreLocalization [Fact (IsPrimeRing R)] [IsNoetherianRing R] :
    IsSimpleRing R[R⁰⁻¹] := by
  have hP : IsPrimeRing R := Fact.out
  have : Nontrivial R := (isPrimeRing_iff.mp hP).1
  have : Nontrivial R[R⁰⁻¹] := nontrivial_of_nonZeroDivisors le_rfl
  refine IsSimpleRing.of_eq_bot_or_eq_top fun T => ?_
  by_cases hT : T = ⊥
  · exact Or.inl hT
  right
  obtain ⟨q, hqT, hq0⟩ : ∃ q ∈ T, q ≠ 0 := by
    by_contra h
    push Not at h
    exact hT (TwoSidedIdeal.ext fun x => ⟨fun hx => (TwoSidedIdeal.mem_bot _).mpr (h x hx),
      fun hx => by rw [(TwoSidedIdeal.mem_bot _).mp hx]; exact T.zero_mem⟩)
  obtain ⟨r, s, hs, hrs⟩ := exists_toQuot_mul_eq q
  let I : Ideal R := Ideal.comap (toQuot R) (TwoSidedIdeal.asIdeal T)
  have hmemI : ∀ x, x ∈ I ↔ toQuot R x ∈ T := fun x => by
    rw [Ideal.mem_comap, TwoSidedIdeal.mem_asIdeal]
  have : I.IsTwoSided := ⟨fun b ha => by
    rw [hmemI, map_mul]
    exact T.mul_mem_right _ _ ((hmemI _).mp ha)⟩
  have hrI : r ∈ I := by
    rw [hmemI, ← hrs]
    exact T.mul_mem_left _ _ hqT
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [map_zero] at hrs
    exact hq0 ((isUnit_toQuot hs).mul_right_eq_zero.mp hrs)
  have hI : I ≠ ⊥ := fun h => hr0 (by rwa [h, Submodule.mem_bot] at hrI)
  obtain ⟨c, hcI, hc⟩ := hP.exists_mem_nonZeroDivisors hI
  obtain ⟨u, hu⟩ := isUnit_toQuot hc
  have hcT : (u : R[R⁰⁻¹]) ∈ T := by rw [hu]; exact (hmemI c).mp hcI
  refine TwoSidedIdeal.ext fun y => ⟨fun _ => TwoSidedIdeal.mem_top _, fun _ => ?_⟩
  have : y = y * ↑u⁻¹ * ↑u := by rw [mul_assoc, Units.inv_mul, mul_one]
  rw [this]
  exact T.mul_mem_left _ _ hcT

/-- For a prime left noetherian ring, the classical left quotient ring is simple artinian. -/
theorem isSimpleRing_and_isArtinianRing_oreLocalization [Fact (IsPrimeRing R)]
    [IsNoetherianRing R] : IsSimpleRing R[R⁰⁻¹] ∧ IsArtinianRing R[R⁰⁻¹] :=
  ⟨isSimpleRing_oreLocalization, isArtinianRing_oreLocalization⟩

end TwoSided

section Right

open MulOpposite

instance [h : Fact (IsSemiprimeRing R)] : Fact (IsSemiprimeRing Rᵐᵒᵖ) :=
  ⟨isSemiprimeRing_op_iff.mpr h.out⟩

instance [h : Fact (IsPrimeRing R)] : Fact (IsPrimeRing Rᵐᵒᵖ) :=
  ⟨isPrimeRing_op_iff.mpr h.out⟩

theorem op_mem_nonZeroDivisors_iff {c : R} : op c ∈ Rᵐᵒᵖ⁰ ↔ c ∈ R⁰ := by
  rw [mem_nonZeroDivisors_iff, mem_nonZeroDivisors_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x hx => (op_eq_zero_iff _).mp (h2 (op x) (by rw [← op_mul, hx, op_zero])),
      fun x hx => (op_eq_zero_iff _).mp (h1 (op x) (by rw [← op_mul, hx, op_zero]))⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun y hy => (unop_eq_zero_iff _).mp (h2 _ (by simpa using congrArg unop hy)),
      fun y hy => (unop_eq_zero_iff _).mp (h1 _ (by simpa using congrArg unop hy))⟩

/-- **Goldie's key lemma, right form**: an essential right ideal of a semiprime right noetherian
ring contains a regular element. -/
theorem exists_op_mem_of_isEssential_right (hR : IsSemiprimeRing R) [IsNoetherianRing Rᵐᵒᵖ]
    {E : Ideal Rᵐᵒᵖ} (hE : IsEssential E) : ∃ c ∈ R⁰, op c ∈ E := by
  obtain ⟨c, hcE, hc⟩ :=
    exists_mem_nonZeroDivisors_of_isEssential (isSemiprimeRing_op_iff.mpr hR) hE
  exact ⟨unop c, (op_mem_nonZeroDivisors_iff (c := unop c)).mp hc, hcE⟩

/-- A right ideal of a right noetherian ring containing a regular element is essential. -/
theorem isEssential_right_of_op_mem [IsNoetherianRing Rᵐᵒᵖ] {E : Ideal Rᵐᵒᵖ} {c : R}
    (hc : c ∈ R⁰) (hcE : op c ∈ E) : IsEssential E :=
  isEssential_of_mem_nonZeroDivisors hcE (op_mem_nonZeroDivisors_iff.mpr hc)

theorem isEssential_right_iff_exists_mem_nonZeroDivisors (hR : IsSemiprimeRing R)
    [IsNoetherianRing Rᵐᵒᵖ] {E : Ideal Rᵐᵒᵖ} : IsEssential E ↔ ∃ c ∈ R⁰, op c ∈ E :=
  ⟨exists_op_mem_of_isEssential_right hR, fun ⟨_, hc, hcE⟩ => isEssential_right_of_op_mem hc hcE⟩

/-- In a semiprime right noetherian ring, `c` is regular iff `r(c) = 0`. -/
theorem mem_nonZeroDivisors_iff_forall_mul_eq_zero_right (hR : IsSemiprimeRing R)
    [IsNoetherianRing Rᵐᵒᵖ] {c : R} : c ∈ R⁰ ↔ ∀ y : R, c * y = 0 → y = 0 := by
  rw [← op_mem_nonZeroDivisors_iff,
    mem_nonZeroDivisors_iff_forall_mul_eq_zero (isSemiprimeRing_op_iff.mpr hR)]
  constructor
  · intro h y hy
    exact (op_eq_zero_iff _).mp (h (op y) (by rw [← op_mul, hy, op_zero]))
  · intro h y hy
    exact (unop_eq_zero_iff _).mp (h _ (by simpa using congrArg unop hy))

/-- **Right Ore condition** for the regular elements of a semiprime right noetherian ring:
`r s' = s r'` with `s'` regular. -/
theorem exists_rightOreCondition (hR : IsSemiprimeRing R) [IsNoetherianRing Rᵐᵒᵖ] (r : R)
    {s : R} (hs : s ∈ R⁰) : ∃ r' : R, ∃ s' ∈ R⁰, r * s' = s * r' := by
  obtain ⟨r', s', hs', h⟩ :=
    exists_oreCondition (isSemiprimeRing_op_iff.mpr hR) (op r) (op_mem_nonZeroDivisors_iff.mpr hs)
  refine ⟨unop r', unop s', (op_mem_nonZeroDivisors_iff (c := unop s')).mp hs', ?_⟩
  simpa using congrArg unop h

instance (H : Ideal R) [H.IsTwoSided] : (opIdeal H).IsTwoSided :=
  ⟨fun b ha => by
    rw [mem_opIdeal] at ha ⊢
    rw [unop_mul]
    exact H.mul_mem_left _ ha⟩

theorem opIdeal_ne_bot {I : Ideal R} [I.IsTwoSided] (hI : I ≠ ⊥) : opIdeal I ≠ ⊥ := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  intro h
  have : op a ∈ opIdeal I := mem_opIdeal.mpr ha
  rw [h, Submodule.mem_bot] at this
  exact ha0 ((op_eq_zero_iff _).mp this)

/-- A nonzero two-sided ideal of a prime right noetherian ring contains a regular element. -/
theorem IsPrimeRing.exists_mem_nonZeroDivisors_right (hP : IsPrimeRing R)
    [IsNoetherianRing Rᵐᵒᵖ] {I : Ideal R} [I.IsTwoSided] (hI : I ≠ ⊥) : ∃ c ∈ I, c ∈ R⁰ := by
  obtain ⟨c, hcI, hc⟩ :=
    (isPrimeRing_op_iff.mpr hP).exists_mem_nonZeroDivisors (opIdeal_ne_bot hI)
  exact ⟨unop c, mem_opIdeal.mp hcI, (op_mem_nonZeroDivisors_iff (c := unop c)).mp hc⟩

/-- In a semiprime right noetherian ring, a two-sided ideal with zero left annihilator contains
a regular element. -/
theorem IsSemiprimeRing.exists_mem_nonZeroDivisors_right_of_leftAnn_eq_bot
    (hR : IsSemiprimeRing R) [IsNoetherianRing Rᵐᵒᵖ] {I : Ideal R} [I.IsTwoSided]
    (h : leftAnn (I : Set R) = ⊥) : ∃ c ∈ I, c ∈ R⁰ := by
  have h' : rann (opIdeal I) = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    have hx' : unop x ∈ leftAnn (I : Set R) := mem_leftAnn.mpr fun a ha => by
      have := mem_rann.mp hx (op a) (mem_opIdeal.mpr ha)
      simpa using congrArg unop this
    rw [h, Submodule.mem_bot] at hx'
    exact (unop_eq_zero_iff _).mp hx'
  obtain ⟨c, hcI, hc⟩ :=
    (isSemiprimeRing_op_iff.mpr hR).exists_mem_nonZeroDivisors_of_rann_eq_bot h'
  exact ⟨unop c, mem_opIdeal.mp hcI, (op_mem_nonZeroDivisors_iff (c := unop c)).mp hc⟩

/-- In a semiprime right noetherian ring, a two-sided ideal with zero right annihilator contains
a regular element. -/
theorem IsSemiprimeRing.exists_mem_nonZeroDivisors_right_of_rann_eq_bot
    (hR : IsSemiprimeRing R) [IsNoetherianRing Rᵐᵒᵖ] {I : Ideal R} [I.IsTwoSided]
    (h : rann I = ⊥) : ∃ c ∈ I, c ∈ R⁰ :=
  hR.exists_mem_nonZeroDivisors_right_of_leftAnn_eq_bot (by rw [hR.leftAnn_eq_rann, h])

variable (R) in
/-- The **classical right quotient ring** `{r s⁻¹}` of a semiprime right noetherian ring,
realized as the opposite of the left quotient ring of `Rᵐᵒᵖ`. -/
abbrev RightQuotientRing [Fact (IsSemiprimeRing R)] [IsNoetherianRing Rᵐᵒᵖ] : Type _ :=
  (OreLocalization (nonZeroDivisors Rᵐᵒᵖ) Rᵐᵒᵖ)ᵐᵒᵖ

section RightQuot

variable [Fact (IsSemiprimeRing R)] [IsNoetherianRing Rᵐᵒᵖ]

variable (R) in
/-- The embedding `R → RightQuotientRing R`. -/
noncomputable def toRightQuot : R →+* RightQuotientRing R where
  toFun r := op (toQuot Rᵐᵒᵖ (op r))
  map_one' := by
    show op (toQuot Rᵐᵒᵖ (op 1)) = 1
    rw [op_one, map_one, op_one]
  map_mul' a b := by
    show op (toQuot Rᵐᵒᵖ (op (a * b))) = op (toQuot Rᵐᵒᵖ (op a)) * op (toQuot Rᵐᵒᵖ (op b))
    rw [op_mul, map_mul, op_mul]
  map_zero' := by
    show op (toQuot Rᵐᵒᵖ (op 0)) = 0
    rw [op_zero, map_zero, op_zero]
  map_add' a b := by
    show op (toQuot Rᵐᵒᵖ (op (a + b))) = op (toQuot Rᵐᵒᵖ (op a)) + op (toQuot Rᵐᵒᵖ (op b))
    rw [op_add, map_add, op_add]

theorem toRightQuot_apply (r : R) : toRightQuot R r = op (toQuot Rᵐᵒᵖ (op r)) := rfl

theorem toRightQuot_injective : Function.Injective (toRightQuot R) := fun _ _ h =>
  op_injective (toQuot_injective (op_injective h))

/-- Regular elements become units in the right quotient ring. -/
theorem isUnit_toRightQuot {s : R} (hs : s ∈ R⁰) : IsUnit (toRightQuot R s) :=
  (isUnit_toQuot (op_mem_nonZeroDivisors_iff.mpr hs)).op

/-- Every element of the right quotient ring is a right fraction `r s⁻¹`: `q s = r`. -/
theorem exists_mul_toRightQuot_eq (q : RightQuotientRing R) :
    ∃ r : R, ∃ s ∈ R⁰, q * toRightQuot R s = toRightQuot R r := by
  obtain ⟨r, s, hs, h⟩ := exists_toQuot_mul_eq (unop q)
  refine ⟨unop r, unop s, (op_mem_nonZeroDivisors_iff (c := unop s)).mp hs, ?_⟩
  have := congrArg op h
  rw [op_mul, op_unop] at this
  exact this

/-- **Goldie's theorem, right form**: the classical right quotient ring of a semiprime right
noetherian ring is semisimple (artinian). -/
theorem isSemisimpleRing_rightQuotientRing : IsSemisimpleRing (RightQuotientRing R) :=
  inferInstance

theorem isArtinianRing_rightQuotientRing : IsArtinianRing (RightQuotientRing R) :=
  inferInstance

end RightQuot

/-- For a prime right noetherian ring, the classical right quotient ring is simple artinian. -/
theorem isSimpleRing_rightQuotientRing [Fact (IsPrimeRing R)] [IsNoetherianRing Rᵐᵒᵖ] :
    IsSimpleRing (RightQuotientRing R) ∧ IsArtinianRing (RightQuotientRing R) := by
  have : IsSimpleRing (OreLocalization (nonZeroDivisors Rᵐᵒᵖ) Rᵐᵒᵖ) :=
    isSimpleRing_oreLocalization
  exact ⟨inferInstance, inferInstance⟩

end Right

end JacobsonConjecture
