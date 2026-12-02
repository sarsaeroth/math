/-
Copyright: see repository README.

# FBN rings: primitive factors and the reduction of JC to Gabriel's condition (H)

Uses the definitions `IsLeftBounded`, `IsLeftFBN` of `Bounded.lean` (layer 4b). Left-module mirrors
of the paper's right-handed statements (Table 1, FBN row; `cor:fbn`; the remark after it).

* `isArtinianRing_of_isLeftBounded_of_faithful`: a prime, left bounded ring, noetherian on both
  sides, with a faithful simple left module is artinian. (A maximal left ideal `m` with
  `R/m ≅ V` cannot be essential, since it would contain a nonzero ideal killing `V`; so some
  `L ≠ 0` embeds in `V`, the socle is a nonzero ideal, hence essential (prime ring), and
  Ginn–Moss applies.)
* `IsLeftFBN.isArtinianRing_quotient_annihilator`: **primitive factor rings of a left FBN ring
  (noetherian on both sides) are artinian.**
* `GabrielH R`: Gabriel's condition (H), every finitely generated left module is finitely
  annihilated; `GabrielHsi R`: the same for finitely generated subdirectly irreducible modules.
* `leftModuleJC_of_gabrielHsi`, `jOmega_eq_bot_of_gabrielHsi` (and the `GabrielH` forms):
  (H) for s.i. modules implies left module JC and `J_ω = 0` (via `finann`). Together with
  Cauchon's theorem "left FBN ⇒ (H)", which is **not** formalized here, this is Jategaonkar's
  module JC for FBN rings.
-/
import FinAnn
import Bounded

universe u

namespace JacobsonConjecture

open Submodule Function

set_option linter.style.haveILetI false

section Primitive

variable {R : Type u} [Ring R]

/-- A prime, left bounded ring, noetherian on both sides, which has a faithful simple left module
is (left and right) artinian. -/
theorem isArtinianRing_of_isLeftBounded_of_faithful [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hP : IsPrimeRing R) (hB : IsLeftBounded R) {V : Type*} [AddCommGroup V] [Module R V]
    [IsSimpleModule R V] (hV : Module.annihilator R V = ⊥) :
    IsArtinianRing R ∧ IsArtinianRing Rᵐᵒᵖ := by
  haveI : Nontrivial V := IsSimpleModule.nontrivial R V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let f : R →ₗ[R] V := LinearMap.toSpanSingleton R V v
  have hspan : ∀ y : V, ∃ r : R, r • v = y := by
    intro y
    have htop : Submodule.span R {v} = ⊤ := by
      rcases IsSimpleOrder.eq_bot_or_eq_top (Submodule.span R {v}) with h | h
      · exact absurd (Submodule.span_singleton_eq_bot.mp h) hv
      · exact h
    have hy : y ∈ Submodule.span R {v} := htop ▸ Submodule.mem_top
    exact Submodule.mem_span_singleton.mp hy
  set m := LinearMap.ker f
  have hmem : ∀ x : R, x ∈ m ↔ x • v = 0 := fun x => by
    simp [m, f]
  -- `m` is not essential: it would contain a nonzero two-sided ideal, which kills `V`
  have hm : ¬ IsEssential m := by
    intro he
    obtain ⟨I, hI2, hI0, hIm⟩ := hB m he
    apply hI0
    rw [eq_bot_iff, ← hV]
    intro x hx
    rw [Module.mem_annihilator]
    intro y
    obtain ⟨r, rfl⟩ := hspan y
    have hxr : x * r ∈ m := hIm (hI2.mul_mem_of_left r hx)
    rw [← mul_smul]
    exact (hmem _).mp hxr
  rw [isEssential_iff_inf_ne_bot] at hm
  push Not at hm
  obtain ⟨L, hL0, hLm⟩ := hm
  -- `L` embeds in `V`, so it is semisimple and lies in the socle
  have hinj : Injective (f.comp L.subtype) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply] at hx
    have hx' : (x : R) ∈ m ⊓ L := ⟨hx, x.2⟩
    rw [hLm, Submodule.mem_bot] at hx'
    rw [Submodule.mem_bot]
    exact Subtype.ext hx'
  haveI : IsSemisimpleModule R L := IsSemisimpleModule.of_injective _ hinj
  have hsoc : soc R R ≠ ⊥ := fun h =>
    hL0 (le_bot_iff.mp (h ▸ le_soc_of_isSemisimpleModule L))
  exact ginnMoss (hP.isEssential_of_ne_bot hsoc)

/-- **Primitive factor rings of left FBN rings are artinian** (noetherian on both sides): for a
simple left module `V`, `R ⧸ ann V` is artinian. -/
theorem IsLeftFBN.isArtinianRing_quotient_annihilator [IsNoetherianRing R]
    [IsNoetherianRing Rᵐᵒᵖ] (hR : IsLeftFBN R) (V : Type*) [AddCommGroup V] [Module R V]
    [IsSimpleModule R V] : IsArtinianRing (R ⧸ Module.annihilator R V) := by
  set P := Module.annihilator R V
  have hPp : IsPrimeTwoSided P := isPrimeTwoSided_annihilator V
  letI : Module (R ⧸ P) V := (Module.isTorsionBySet_annihilator (R := R) (M := V)).module
  have hcompat : ∀ (s : R) (m : V), Ideal.Quotient.mk P s • m = s • m := fun _ _ => rfl
  haveI : IsSimpleModule (R ⧸ P) V := by
    rw [isSimpleModule_iff,
      (submoduleRestrictIso _ Ideal.Quotient.mk_surjective hcompat).isSimpleOrder_iff,
      ← isSimpleModule_iff]
    infer_instance
  have hV : Module.annihilator (R ⧸ P) V = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, Module.mem_annihilator]
    intro y
    exact (Module.mem_annihilator.mp hq) y
  exact (isArtinianRing_of_isLeftBounded_of_faithful (isPrimeRing_quotient hPp) (hR P hPp) hV).1

end Primitive

section ConditionH

variable (R : Type u) [Ring R]

/-- **Gabriel's condition (H)** (left form): every finitely generated left module is finitely
annihilated. Cauchon's theorem (not formalized here) says that left FBN left noetherian rings
satisfy (H). -/
def GabrielH : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Finite R M → IsFinitelyAnnihilated R M

/-- Condition (H) restricted to finitely generated subdirectly irreducible modules (all that the
finite-annihilation criterion needs). -/
def GabrielHsi : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Finite R M →
    IsSubdirectlyIrreducible R M → IsFinitelyAnnihilated R M

variable {R}

theorem GabrielH.gabrielHsi (h : GabrielH R) : GabrielHsi R := fun M _ _ hfin _ => h M hfin

/-- (H) for s.i. modules gives (FA_k) for every `k`. -/
theorem FA_of_gabrielHsi [IsNoetherianRing R] (h : GabrielHsi R) (k : ℕ) : FA R k :=
  fun _ hK => h _ inferInstance hK

/-- **(H) ⇒ left module JC** (noetherian on both sides): Jategaonkar's module JC for rings
satisfying Gabriel's condition, via `finann`. -/
theorem leftModuleJC_of_gabrielHsi [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (h : GabrielHsi R) : LeftModuleJC R := by
  by_contra hJC
  obtain ⟨W, _, _, hfin, hsi, hpow⟩ := not_leftModuleJC_iff_exists_witness.mp hJC
  exact not_isFinitelyAnnihilated_of_witness hsi hpow (h W hfin hsi)

/-- **(H) ⇒ JC**: `J_ω = 0` for a ring noetherian on both sides satisfying (H) for s.i. modules. -/
theorem jOmega_eq_bot_of_gabrielHsi [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (h : GabrielHsi R) : jOmega R = ⊥ :=
  jOmega_eq_bot_of_FA 1 (FA_of_gabrielHsi h 1)

theorem leftModuleJC_of_gabrielH [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (h : GabrielH R) : LeftModuleJC R :=
  leftModuleJC_of_gabrielHsi h.gabrielHsi

theorem jOmega_eq_bot_of_gabrielH [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (h : GabrielH R) : jOmega R = ⊥ :=
  jOmega_eq_bot_of_gabrielHsi h.gabrielHsi

/-- Over a left artinian ring every module (finitely generated or not) is finitely annihilated:
the finite intersections of annihilators of elements satisfy DCC. -/
theorem isFinitelyAnnihilated_of_isArtinianRing [IsArtinianRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : IsFinitelyAnnihilated R M := by
  classical
  -- minimal element among the left ideals `⋂_{x ∈ F} ann x`, `F` finite
  let 𝒮 : Set (Ideal R) := {A | ∃ F : Finset M, A = ⨅ x ∈ F, LinearMap.ker (LinearMap.toSpanSingleton R M x)}
  obtain ⟨A, ⟨F, rfl⟩, hmin⟩ :=
    (wellFounded_lt (α := Ideal R)).has_min 𝒮 ⟨⊤, ∅, by simp⟩
  refine ⟨F.card, fun i => (F.equivFin.symm i : M), fun r hr x => ?_⟩
  have hrF : r ∈ ⨅ y ∈ F, LinearMap.ker (LinearMap.toSpanSingleton R M y) := by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    intro y hy
    simpa using hr (F.equivFin ⟨y, hy⟩)
  -- adding `x` cannot shrink the intersection
  have hle : (⨅ y ∈ insert x F, LinearMap.ker (LinearMap.toSpanSingleton R M y)) =
      ⨅ y ∈ F, LinearMap.ker (LinearMap.toSpanSingleton R M y) := by
    refine le_antisymm (iInf₂_mono' fun y hy => ⟨y, Finset.mem_insert_of_mem hy, le_rfl⟩) ?_
    by_contra hne
    exact hmin _ ⟨insert x F, rfl⟩ (lt_of_le_of_ne
      (iInf₂_mono' fun y hy => ⟨y, Finset.mem_insert_of_mem hy, le_rfl⟩) fun h => hne h.ge)
  rw [← hle] at hrF
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hrF
  exact hrF x (Finset.mem_insert_self x F)

/-- Rings that are left artinian satisfy (H). -/
theorem gabrielH_of_isArtinianRing [IsArtinianRing R] : GabrielH R :=
  fun M _ _ _ => isFinitelyAnnihilated_of_isArtinianRing M

end ConditionH

end JacobsonConjecture
