/-
Copyright: see repository README.

# A prime noetherian ring with a simple torsion-free module is simple artinian
# (paper Lemma `lem:goldietors`(b))

* `isTwoSided_soc_self`: the left socle `soc B B` is a two-sided ideal.
* `IsPrimeRing.isSemisimpleRing_of_torsionFree_simple` (**Lemma `lem:goldietors`(b)**): a prime
  left noetherian ring `B` with a simple left module `W` that is torsion-free (`c • w = 0` with `c`
  regular forces `w = 0`) is semisimple, simple and artinian.

Proof as in the paper: for `w ≠ 0`, `l(w)` is not essential (Goldie: it would contain a regular
element), so a nonzero left ideal `L'` with `L' ∩ l(w) = 0` embeds in `W` and is simple; the left
socle is a nonzero two-sided ideal, so it contains a regular `c`; `B ≅ Bc ⊆ soc` is semisimple.
A nonzero two-sided ideal contains a regular `c`; `x ↦ x c` is an injective endomorphism of the
artinian module `B`, hence surjective, so `x c = 1` for some `x` and the ideal is `B`.
(Lemma `lem:goldietors`(a) is `exists_smul_eq_zero_of_isEssential_torsion` in `HeartTorsion`.)
-/
import Goldie

namespace JacobsonConjecture

open Submodule nonZeroDivisors

variable {B : Type*} [Ring B]

/-- The left socle of a ring is a two-sided ideal. -/
theorem isTwoSided_soc_self : Ideal.IsTwoSided (soc B B) :=
  ⟨fun b ha => by
    have := map_soc_le (LinearMap.toSpanSingleton B B b) (Submodule.mem_map_of_mem ha)
    simpa using this⟩

/-- **Lemma `lem:goldietors`(b).** A prime left noetherian ring with a simple torsion-free left
module is simple artinian (and semisimple). -/
theorem IsPrimeRing.isSemisimpleRing_of_torsionFree_simple (hB : IsPrimeRing B)
    [IsNoetherianRing B] {W : Type*} [AddCommGroup W] [Module B W] [IsSimpleModule B W]
    (htf : ∀ c ∈ B⁰, ∀ w : W, c • w = 0 → w = 0) :
    IsSemisimpleRing B ∧ IsSimpleRing B ∧ IsArtinianRing B := by
  have : Nontrivial B := (isPrimeRing_iff.mp hB).1
  have : Nontrivial W := IsSimpleModule.nontrivial B W
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  let g : B →ₗ[B] W := LinearMap.toSpanSingleton B W w
  have hg : ∀ x, g x = x • w := fun x => by simp [g]
  -- `l(w)` is not essential
  have hness : ¬ IsEssential (LinearMap.ker g) := by
    intro hE
    obtain ⟨c, hcK, hc⟩ := exists_mem_nonZeroDivisors_of_isEssential hB.isSemiprimeRing hE
    exact hw (htf c hc w (by rw [← hg]; exact hcK))
  obtain ⟨L, hdisj, hL⟩ : ∃ L : Ideal B, Disjoint (LinearMap.ker g) L ∧ L ≠ ⊥ := by
    by_contra h
    push Not at h
    exact hness fun L hL => h L hL
  -- `L` embeds in `W`, so it is simple
  let gL : L →ₗ[B] W := g.comp L.subtype
  have hinj : Function.Injective gL := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hx' : (x : B) ∈ LinearMap.ker g := hx
    have := Submodule.disjoint_def.mp hdisj _ hx' x.2
    simp [Subtype.ext_iff, this]
  have hsurj : Function.Surjective gL := by
    rw [← LinearMap.range_eq_top]
    refine (eq_bot_or_eq_top (LinearMap.range gL)).resolve_left fun h => hL ?_
    rw [eq_bot_iff]
    intro x hx
    have : gL ⟨x, hx⟩ = 0 := by
      have : gL ⟨x, hx⟩ ∈ LinearMap.range gL := LinearMap.mem_range_self _ _
      rwa [h, Submodule.mem_bot] at this
    have := hinj (this.trans (map_zero gL).symm)
    rw [Submodule.mem_bot]
    simpa using congrArg Subtype.val this
  have hLs : IsSimpleModule B L :=
    IsSimpleModule.congr (LinearEquiv.ofBijective gL ⟨hinj, hsurj⟩)
  -- the socle is nonzero and two-sided, so it contains a regular element
  have hsoc : (soc B B : Ideal B) ≠ ⊥ := fun h => hL (eq_bot_iff.mpr ((le_soc L).trans h.le))
  have := isTwoSided_soc_self (B := B)
  obtain ⟨c, hcS, hc⟩ := hB.exists_mem_nonZeroDivisors hsoc
  have hcr : ∀ y : B, y * c = 0 → y = 0 := (mem_nonZeroDivisors_iff.mp hc).2
  let m : B →ₗ[B] B := LinearMap.toSpanSingleton B B c
  have hm : ∀ x, m x = x * c := fun x => by simp [m]
  have hmS : ∀ x, m x ∈ soc B B := fun x => by
    rw [hm]
    exact (soc B B).smul_mem x hcS
  have hminj : Function.Injective m := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, hm] at hx
    rw [Submodule.mem_bot]
    exact hcr x hx
  have hss : IsSemisimpleModule B B :=
    IsSemisimpleModule.of_injective (LinearMap.codRestrict (soc B B) m hmS)
      (fun x y h => hminj (congrArg Subtype.val h))
  have hss' : IsSemisimpleRing B := hss
  have hart : IsArtinianRing B := inferInstance
  refine ⟨hss', ?_, hart⟩
  refine IsSimpleRing.of_eq_bot_or_eq_top fun T => ?_
  by_cases hT : T = ⊥
  · exact Or.inl hT
  right
  obtain ⟨q, hqT, hq0⟩ : ∃ q ∈ T, q ≠ 0 := by
    by_contra h
    push Not at h
    exact hT (TwoSidedIdeal.ext fun x => ⟨fun hx => (TwoSidedIdeal.mem_bot _).mpr (h x hx),
      fun hx => by rw [(TwoSidedIdeal.mem_bot _).mp hx]; exact T.zero_mem⟩)
  let I : Ideal B := TwoSidedIdeal.asIdeal T
  have hmemI : ∀ x, x ∈ I ↔ x ∈ T := fun x => TwoSidedIdeal.mem_asIdeal
  have : I.IsTwoSided := ⟨fun b ha => (hmemI _).mpr (T.mul_mem_right _ _ ((hmemI _).mp ha))⟩
  have hI : I ≠ ⊥ := fun h => hq0 (by
    have : q ∈ I := (hmemI q).mpr hqT
    rwa [h, Submodule.mem_bot] at this)
  obtain ⟨d, hdI, hd⟩ := hB.exists_mem_nonZeroDivisors hI
  let md : B →ₗ[B] B := LinearMap.toSpanSingleton B B d
  have hmd : ∀ x, md x = x * d := fun x => by simp [md]
  have hmdinj : Function.Injective md := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, hmd] at hx
    rw [Submodule.mem_bot]
    exact (mem_nonZeroDivisors_iff.mp hd).2 x hx
  obtain ⟨x, hx⟩ := IsArtinian.surjective_of_injective_endomorphism md hmdinj 1
  rw [hmd] at hx
  refine TwoSidedIdeal.ext fun y => ⟨fun _ => TwoSidedIdeal.mem_top _, fun _ => ?_⟩
  have : y = y * x * d := by rw [mul_assoc, hx, mul_one]
  rw [this]
  exact T.mul_mem_left _ _ ((hmemI d).mp hdI)

end JacobsonConjecture
