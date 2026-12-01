/-
Copyright: see repository README.

# Bounded rings, FBN rings, and prime factors of Krull dimension `≤ 1` (paper §§5, 7)

Definitions (left ideals are `Ideal R`, right ideals are `Ideal Rᵐᵒᵖ`):
* `IsLeftBounded R`: every essential left ideal contains a nonzero two-sided ideal.
* `IsRightBounded R := IsLeftBounded Rᵐᵒᵖ`: every essential right ideal contains a nonzero
  two-sided ideal (`isRightBounded_iff` states this with two-sided ideals of `R`).
* `IsRightFBN R` / `IsLeftFBN R`: every prime factor ring `R ⧸ P` is right / left bounded.

Results.
* `isPrimeRing_quotient`, `isSemiprimeRing_quotient`, `isSemilocalRing_of_surjective`,
  `isSemilocalRing_quotient`: factor rings by prime / semiprime ideals, factor rings of semilocal
  rings.
* `IsPrimeRing.isRightBounded_of_rK_le_one` and `isRightBounded_quotient_of_rK_le_one`
  (**Lemma `lem:semilocalbdd`**): in a semilocal two-sided noetherian ring `T`, a prime factor
  `T ⧸ P` with `rK (T ⧸ P) ≤ 1` is right bounded.
* `isRightFBN_iff` and `isRightFBN_of_rK_le_one` (**Corollary `cor:semilocalS`(a)**): `T` is
  right FBN iff every prime factor of right Krull dimension `> 1` (i.e. `≥ 2`) is right bounded;
  in particular `rK T ≤ 1` gives right FBN.
* `IsPrimeRing.isEssential_ker_of_kdim_lt`, `IsPrimeRing.not_isLeftBounded_of_kdim_lt`
  (**Proposition `prop:faithsmall`**, left mirror), and `IsPrimeRing.faithsmall`
  (the paper's right-module statement, obtained from the left one for `Rᵐᵒᵖ`): over a prime
  ring noetherian on both sides, a faithful finitely generated right module `C` with
  `Kdim C < rK R` is torsion (every element has an essential right annihilator), and `R` is not
  right bounded.
-/
import KdimTools
import Goldie
import Semilocal
import Symmetry
import HeartAnn

universe u

namespace JacobsonConjecture

open Deviation Submodule Function MulOpposite Ideal

/-! ### Definitions -/

/-- **Left bounded**: every essential left ideal contains a nonzero two-sided ideal. -/
def IsLeftBounded (R : Type*) [Ring R] : Prop :=
  ∀ E : Ideal R, IsEssential E → ∃ I : Ideal R, I.IsTwoSided ∧ I ≠ ⊥ ∧ I ≤ E

/-- **Right bounded**: every essential right ideal (left ideal of `Rᵐᵒᵖ`) contains a nonzero
two-sided ideal. -/
def IsRightBounded (R : Type*) [Ring R] : Prop := IsLeftBounded Rᵐᵒᵖ

/-- **Right FBN**: every prime factor ring is right bounded. -/
def IsRightFBN (R : Type*) [Ring R] : Prop :=
  ∀ (P : Ideal R) [P.IsTwoSided], IsPrimeTwoSided P → IsRightBounded (R ⧸ P)

/-- **Left FBN**: every prime factor ring is left bounded. -/
def IsLeftFBN (R : Type*) [Ring R] : Prop :=
  ∀ (P : Ideal R) [P.IsTwoSided], IsPrimeTwoSided P → IsLeftBounded (R ⧸ P)

section UnopIdeal

variable {R : Type*} [Ring R]

/-- A two-sided ideal of `Rᵐᵒᵖ` as a two-sided ideal of `R`. -/
def unopIdeal (A : Ideal Rᵐᵒᵖ) [A.IsTwoSided] : Ideal R where
  carrier := {x | op x ∈ A}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, op_add] at ha hb ⊢
    exact A.add_mem ha hb
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, smul_eq_mul, op_mul] at hx ⊢
    exact IsTwoSided.mul_mem_of_left (op c) hx

theorem mem_unopIdeal {A : Ideal Rᵐᵒᵖ} [A.IsTwoSided] {x : R} : x ∈ unopIdeal A ↔ op x ∈ A :=
  Iff.rfl

instance (A : Ideal Rᵐᵒᵖ) [A.IsTwoSided] : (unopIdeal A).IsTwoSided :=
  ⟨fun b ha => by
    rw [mem_unopIdeal, op_mul]
    exact A.mul_mem_left _ ha⟩

theorem unopIdeal_ne_bot {A : Ideal Rᵐᵒᵖ} [A.IsTwoSided] (hA : A ≠ ⊥) : unopIdeal A ≠ ⊥ := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
  intro h
  have : a.unop ∈ unopIdeal A := by rw [mem_unopIdeal, op_unop]; exact ha
  rw [h, Submodule.mem_bot] at this
  exact ha0 (unop_injective (by simpa using this))

/-- `R` is right bounded iff every essential right ideal `E` contains `op I` for a nonzero
two-sided ideal `I` of `R`. -/
theorem isRightBounded_iff :
    IsRightBounded R ↔ ∀ E : Ideal Rᵐᵒᵖ, IsEssential E →
      ∃ I : Ideal R, I.IsTwoSided ∧ I ≠ ⊥ ∧ ∀ x ∈ I, op x ∈ E := by
  constructor
  · intro h E hE
    obtain ⟨A, hA2, hA0, hAE⟩ := h E hE
    have := hA2
    exact ⟨unopIdeal A, inferInstance, unopIdeal_ne_bot hA0, fun x hx => hAE hx⟩
  · intro h E hE
    obtain ⟨I, hI2, hI0, hIE⟩ := h E hE
    have := hI2
    exact ⟨opIdeal I, inferInstance, opIdeal_ne_bot hI0, fun x hx => by
      simpa using hIE x.unop (mem_opIdeal.1 hx)⟩

end UnopIdeal

/-! ### Factor rings -/

section Factor

variable {R : Type*} [Ring R]

theorem nontrivial_quotient {P : Ideal R} [P.IsTwoSided] (hP : P ≠ ⊤) : Nontrivial (R ⧸ P) := by
  refine ⟨⟨0, 1, fun h => hP ((Ideal.eq_top_iff_one P).2 ?_)⟩⟩
  have : Ideal.Quotient.mk P 1 = 0 := by rw [map_one]; exact h.symm
  exact Ideal.Quotient.eq_zero_iff_mem.1 this

/-- A factor ring by a prime ideal is a prime ring. -/
theorem isPrimeRing_quotient {P : Ideal R} [P.IsTwoSided] (hP : IsPrimeTwoSided P) :
    IsPrimeRing (R ⧸ P) := by
  obtain ⟨hne, h⟩ := isPrimeTwoSided_iff.1 hP
  rw [isPrimeRing_iff]
  refine ⟨nontrivial_quotient hne, fun a' b' hab => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
  have : ∀ r : R, a * r * b ∈ P := fun r => by
    have := hab (Ideal.Quotient.mk P r)
    rwa [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at this
  rcases h a b this with h | h
  · exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.2 h)
  · exact Or.inr (Ideal.Quotient.eq_zero_iff_mem.2 h)

/-- A factor ring by a semiprime ideal is a semiprime ring. -/
theorem isSemiprimeRing_quotient {P : Ideal R} [P.IsTwoSided] (hP : IsSemiprimeTwoSided P) :
    IsSemiprimeRing (R ⧸ P) := by
  have h := isSemiprimeTwoSided_iff.1 hP
  rw [isSemiprimeRing_iff]
  intro a' ha
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
  refine Ideal.Quotient.eq_zero_iff_mem.2 (h a fun r => ?_)
  have := ha (Ideal.Quotient.mk P r)
  rwa [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at this

/-- A ring that is a surjective image of a semilocal ring is semilocal. -/
theorem isSemilocalRing_of_surjective {S : Type*} [Ring S] [IsSemilocalRing R] (f : R →+* S)
    (hf : Surjective f) : IsSemilocalRing S := by
  have : RingHomSurjective f := ⟨hf⟩
  let g : R ⧸ Ring.jacobson R →+* S ⧸ Ring.jacobson S :=
    Ideal.Quotient.lift (Ring.jacobson R) ((Ideal.Quotient.mk (Ring.jacobson S)).comp f)
      (fun a ha => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ring.le_comap_jacobson f ha)
  have hg : Surjective g := by
    intro y
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, rfl⟩ := hf s
    exact ⟨Ideal.Quotient.mk _ r, by simp [g, Ideal.Quotient.lift_mk]⟩
  exact ⟨RingHom.isSemisimpleRing_of_surjective g hg⟩

theorem isSemilocalRing_quotient [IsSemilocalRing R] (I : Ideal R) [I.IsTwoSided] :
    IsSemilocalRing (R ⧸ I) :=
  isSemilocalRing_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

end Factor

/-! ### Krull dimension `< 1` -/

section KdimOne

theorem isArtinian_of_kdim_lt_one {R : Type*} [Ring R] {M : Type u} [AddCommGroup M]
    [Module R M] (h : kdim R M < 1) : IsArtinian R M := by
  rcases subsingleton_or_nontrivial M with hM | hM
  · infer_instance
  have hne : kdim R M ≠ ⊥ := fun h' => not_subsingleton M ((kdim_eq_bot_iff).1 h')
  have h0 : kdim R M = (((0 : Ordinal.{u}) : WithBot Ordinal.{u}) : WithTop (WithBot Ordinal.{u})) := by
    revert hne h
    generalize kdim R M = x
    intro h hne
    induction x using WithTop.recTopCoe with
    | top => exact absurd h (not_lt.2 le_top)
    | coe y =>
      induction y using WithBot.recBotCoe with
      | bot => exact absurd rfl hne
      | coe o =>
        have h' : ((o : WithBot Ordinal.{u}) : WithTop (WithBot Ordinal.{u})) <
            (((1 : Ordinal.{u}) : WithBot Ordinal.{u}) : WithTop (WithBot Ordinal.{u})) := h
        rw [WithTop.coe_lt_coe, WithBot.coe_lt_coe, Order.lt_one_iff] at h'
        rw [h']
  exact (kdim_eq_zero_iff.1 h0).2

end KdimOne

/-! ### Lemma `lem:semilocalbdd` and Corollary `cor:semilocalS`(a) -/

section Semilocal

variable {R : Type u} [Ring R]

/-- **Lemma `lem:semilocalbdd`, prime-ring form**: a prime, semilocal ring, noetherian on both
sides, with `rK R ≤ 1` is right bounded. -/
theorem IsPrimeRing.isRightBounded_of_rK_le_one [IsSemilocalRing R] [IsNoetherianRing R]
    [IsNoetherianRing Rᵐᵒᵖ] (hR : IsPrimeRing R) (hK : rK R ≤ 1) : IsRightBounded R := by
  intro E hE
  have hRn : Nontrivial R := (isPrimeRing_iff.1 hR).1
  obtain ⟨c, hcreg, hcE⟩ := exists_op_mem_of_isEssential_right hR.isSemiprimeRing hE
  have hcl : ∀ x : R, x * c = 0 → x = 0 := (mem_nonZeroDivisors_iff.mp hcreg).2
  have hcr : ∀ x : R, c * x = 0 → x = 0 := (mem_nonZeroDivisors_iff.mp hcreg).1
  by_cases hJ : Ring.jacobson R = ⊥
  · -- `R` is artinian, so the regular element `c` is a unit and `E = R`.
    have : IsArtinian R R :=
      IsSemilocalRing.isArtinian_of_jacobson_le (by rw [hJ]; exact bot_le)
    have hinj : Injective (LinearMap.toSpanSingleton R R c) := by
      intro x y hxy
      have : (x - y) * c = 0 := by
        simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hxy
        rw [sub_mul, hxy, sub_self]
      exact sub_eq_zero.1 (hcl _ this)
    obtain ⟨x, hx⟩ := IsArtinian.surjective_of_injective_endomorphism _ hinj 1
    simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hx
    have hcx : c * x = 1 := by
      have : (c * x - 1) * c = 0 := by rw [sub_mul, mul_assoc, hx, mul_one, one_mul, sub_self]
      exact sub_eq_zero.1 (hcl _ this)
    have hEtop : E = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have := E.mul_mem_left (op x) hcE
      rwa [← op_mul, hcx, op_one] at this
    exact ⟨⊤, inferInstance, top_ne_bot, hEtop.ge⟩
  · -- `R/cR` has Krull dimension `< 1`, so `R/E` has finite length and is killed by `Jⁿ`.
    have hlt : kdim Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Rᵐᵒᵖ ∙ op c) < 1 :=
      lt_of_lt_of_le (rK_quotient_span_lt c hcr) hK
    have hart : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Rᵐᵒᵖ ∙ op c) := isArtinian_of_kdim_lt_one hlt
    have hle : Rᵐᵒᵖ ∙ op c ≤ E := (span_singleton_le_iff_mem _ _).2 hcE
    have : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ E) :=
      isArtinian_of_surjective _ (Submodule.factor hle) (Submodule.factor_surjective hle)
    obtain ⟨n, hn⟩ := exists_jacobson_pow_le_annihilator (R := Rᵐᵒᵖ) (M := Rᵐᵒᵖ ⧸ E)
    refine ⟨Ring.jacobson Rᵐᵒᵖ ^ n, inferInstance, ?_, ?_⟩
    · intro h0
      have hJop : Ring.jacobson Rᵐᵒᵖ = ⊥ :=
        (isSemiprimeRing_op_iff.mpr hR.isSemiprimeRing).eq_bot_of_pow_eq_bot h0
      apply hJ
      rw [eq_bot_iff]
      intro x hx
      have : op x ∈ Ring.jacobson Rᵐᵒᵖ := mem_jacobson_op_iff.2 hx
      rw [hJop, Submodule.mem_bot] at this
      rw [Submodule.mem_bot]
      exact op_injective (by simpa using this)
    · intro x hx
      have h1 := Module.mem_annihilator.1 (hn hx) (Submodule.Quotient.mk 1)
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
        Submodule.Quotient.mk_eq_zero] at h1
      exact h1

/-- **Lemma `lem:semilocalbdd`.** Let `T` be semilocal and noetherian on both sides, and `P` a
prime ideal with `rK (T ⧸ P) ≤ 1`. Then `T ⧸ P` is right bounded. -/
theorem isRightBounded_quotient_of_rK_le_one {T : Type u} [Ring T] [IsSemilocalRing T]
    [IsNoetherianRing T] [IsNoetherianRing Tᵐᵒᵖ] (P : Ideal T) [P.IsTwoSided]
    (hP : IsPrimeTwoSided P) (hK : rK (T ⧸ P) ≤ 1) : IsRightBounded (T ⧸ P) := by
  have := isSemilocalRing_quotient P
  have : IsNoetherianRing (T ⧸ P) :=
    isNoetherianRing_of_surjective T (T ⧸ P) (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  have : IsNoetherianRing (T ⧸ P)ᵐᵒᵖ := by
    refine isNoetherianRing_of_surjective Tᵐᵒᵖ (T ⧸ P)ᵐᵒᵖ (RingHom.op (Ideal.Quotient.mk P)) ?_
    intro y
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective y.unop
    exact ⟨op x, unop_injective hx⟩
  exact (isPrimeRing_quotient hP).isRightBounded_of_rK_le_one hK

/-- **Corollary `cor:semilocalS`(a)**: a semilocal two-sided noetherian ring is right FBN iff
every prime factor ring of right Krull dimension `> 1` (i.e. `≥ 2`) is right bounded. -/
theorem isRightFBN_iff {T : Type u} [Ring T] [IsSemilocalRing T] [IsNoetherianRing T]
    [IsNoetherianRing Tᵐᵒᵖ] :
    IsRightFBN T ↔ ∀ (P : Ideal T) [P.IsTwoSided], IsPrimeTwoSided P → 1 < rK (T ⧸ P) →
      IsRightBounded (T ⧸ P) := by
  constructor
  · intro h P _ hP _
    exact h P hP
  · intro h P _ hP
    by_cases hK : rK (T ⧸ P) ≤ 1
    · exact isRightBounded_quotient_of_rK_le_one P hP hK
    · exact h P hP (not_le.1 hK)

/-- **Corollary `cor:semilocalS`(a), last sentence**: if `rK T ≤ 1`, then `T` is right FBN. -/
theorem isRightFBN_of_rK_le_one {T : Type u} [Ring T] [IsSemilocalRing T] [IsNoetherianRing T]
    [IsNoetherianRing Tᵐᵒᵖ] (hK : rK T ≤ 1) : IsRightFBN T := fun P _ hP =>
  isRightBounded_quotient_of_rK_le_one P hP ((rK_quotient_ring_le P).trans hK)

end Semilocal

/-! ### Proposition `prop:faithsmall` -/

section FaithSmall

variable {S : Type u} [Ring S]

/-- In a prime right noetherian ring every nonzero left ideal `U` has `Kdim U ≥ lK S`
(first step of `prop:faithsmall`, left mirror). -/
theorem IsPrimeRing.lK_le_kdim_of_ne_bot [IsNoetherianRing Sᵐᵒᵖ] (hS : IsPrimeRing S)
    {U : Ideal S} (hU : U ≠ ⊥) : lK S ≤ kdim S U := by
  obtain ⟨s, f, hf⟩ := hS.exists_injective_pi hU
  have h1 : lK S ≤ kdim S (s → U) := kdim_le_of_injective f hf
  rw [kdim_congr (LinearEquiv.funCongrLeft S U s.equivFin.symm)] at h1
  exact h1.trans (kdim_fin_pi_le _)

/-- **`prop:faithsmall`, torsion part** (left mirror): over a prime right noetherian ring, a
module `C` with `Kdim C < lK S` is torsion: every `x` has an essential left annihilator. -/
theorem IsPrimeRing.isEssential_ker_of_kdim_lt [IsNoetherianRing Sᵐᵒᵖ] (hS : IsPrimeRing S)
    {C : Type u} [AddCommGroup C] [Module S C] (hK : kdim S C < lK S) (x : C) :
    IsEssential (LinearMap.ker (LinearMap.toSpanSingleton S C x)) := by
  intro L hdisj
  by_contra hL
  have hinj : Injective ((LinearMap.toSpanSingleton S C x).comp L.subtype) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker] at hy
    rw [Submodule.mem_bot]
    apply Subtype.ext
    exact (Submodule.disjoint_def.1 hdisj) y.1 (LinearMap.mem_ker.2 hy) y.2
  have h1 := kdim_le_of_injective _ hinj
  have h2 := hS.lK_le_kdim_of_ne_bot hL
  exact lt_irrefl _ (lt_of_le_of_lt (h2.trans h1) hK)

/-- In a prime ring, finitely many nonzero two-sided ideals have a common nonzero element. -/
theorem IsPrimeRing.exists_ne_zero_forall_mem (hS : IsPrimeRing S) {ι : Type*} (s : Finset ι)
    (I : ι → Ideal S) (hI2 : ∀ i, (I i).IsTwoSided) (hI : ∀ i, I i ≠ ⊥) :
    ∃ a : S, a ≠ 0 ∧ ∀ i ∈ s, a ∈ I i := by
  classical
  have hn : Nontrivial S := (isPrimeRing_iff.1 hS).1
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert j s _ ih =>
    obtain ⟨a, ha0, ha⟩ := ih
    obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hI j)
    have : ¬ ∀ r : S, a * r * b = 0 := fun h => by
      rcases (isPrimeRing_iff.1 hS).2 a b h with h | h
      · exact ha0 h
      · exact hb0 h
    push Not at this
    obtain ⟨r, hr⟩ := this
    refine ⟨a * r * b, hr, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact (I i).mul_mem_left _ hb
    · have := hI2 i
      exact IsTwoSided.mul_mem_of_left b (IsTwoSided.mul_mem_of_left r (ha i hi))

/-- **`prop:faithsmall`, unboundedness part** (left mirror): over a prime ring noetherian on
both sides, if a faithful finitely generated module `C` has `Kdim C < lK S`, then `S` is not
left bounded. -/
theorem IsPrimeRing.not_isLeftBounded_of_kdim_lt [IsNoetherianRing Sᵐᵒᵖ] (hS : IsPrimeRing S)
    {C : Type u} [AddCommGroup C] [Module S C] [Module.Finite S C]
    (hfaith : Module.annihilator S C = ⊥) (hK : kdim S C < lK S) : ¬ IsLeftBounded S := by
  classical
  intro hB
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := S) (M := C)
  have hex : ∀ i : Fin n, ∃ I : Ideal S, I.IsTwoSided ∧ I ≠ ⊥ ∧
      I ≤ LinearMap.ker (LinearMap.toSpanSingleton S C (g i)) := fun i =>
    hB _ (hS.isEssential_ker_of_kdim_lt hK (g i))
  choose I hI2 hI0 hIle using hex
  obtain ⟨a, ha0, ha⟩ := hS.exists_ne_zero_forall_mem Finset.univ I hI2 hI0
  -- `a S` kills every generator, hence `C`
  let N : Submodule S C :=
    { carrier := {m | ∀ r : S, (a * r) • m = 0}
      add_mem' := fun hm hm' r => by rw [smul_add, hm r, hm' r, add_zero]
      zero_mem' := fun r => smul_zero _
      smul_mem' := fun c m hm r => by rw [← mul_smul, mul_assoc, hm] }
  have hN : (⊤ : Submodule S C) ≤ N := by
    rw [← hg, Submodule.span_le]
    rintro _ ⟨i, rfl⟩ r
    have := hI2 i
    have : a * r ∈ I i := IsTwoSided.mul_mem_of_left r (ha i (Finset.mem_univ i))
    have := hIle i this
    rwa [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at this
  have hmem : a ∈ Module.annihilator S C := Module.mem_annihilator.2 fun m => by
    have := hN (Submodule.mem_top (x := m)) 1
    rwa [mul_one] at this
  rw [hfaith, Submodule.mem_bot] at hmem
  exact ha0 hmem

/-- **Proposition `prop:faithsmall`** (the paper's right-module statement). Let `R` be a prime
ring, noetherian on both sides, and `C` a finitely generated faithful right `R`-module (a left
`Rᵐᵒᵖ`-module) with `Kdim C < rK R`. Then `C` is torsion (every element has an essential right
annihilator), and `R` is not right bounded. -/
theorem IsPrimeRing.faithsmall {R : Type u} [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hR : IsPrimeRing R) {C : Type u} [AddCommGroup C] [Module Rᵐᵒᵖ C] [Module.Finite Rᵐᵒᵖ C]
    (hfaith : Module.annihilator Rᵐᵒᵖ C = ⊥) (hK : kdim Rᵐᵒᵖ C < rK R) :
    (∀ x : C, IsEssential (LinearMap.ker (LinearMap.toSpanSingleton Rᵐᵒᵖ C x))) ∧
      ¬ IsRightBounded R :=
  ⟨(isPrimeRing_op_iff.mpr hR).isEssential_ker_of_kdim_lt hK,
    (isPrimeRing_op_iff.mpr hR).not_isLeftBounded_of_kdim_lt hfaith hK⟩

end FaithSmall

end JacobsonConjecture
