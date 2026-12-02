/-
Copyright: see repository README.

# Essential submodules and the socle

Foundations for noncommutative noetherian ring theory (layer 1). For a module `M` over a ring
`R` (not necessarily commutative):

* `IsEssential N`: `N` meets every nonzero submodule (`N ≤ₑ M`).
  API: `isEssential_iff_inf_ne_bot`, `isEssential_iff_exists_smul` (cyclic criterion),
  `IsEssential.mono`, `IsEssential.inf`, `IsEssential.finset_inf`, `IsEssential.comap`
  (preimages), `IsEssential.trans` (transitivity), `IsEssential.map` (images under essential
  monomorphisms), `exists_disjoint_isEssential_sup` (essential complements).
* `IsEssentialExtension f`: `f` is injective with essential range; closed under composition.
* `soc R M`: the socle, the supremum of all simple submodules; it is semisimple, it contains
  every semisimple submodule, it lies in every essential submodule, and it is essential when `M`
  is artinian.
* `IsSubdirectlyIrreducible R M`: `M` has an essential simple submodule (equivalently a smallest
  nonzero submodule); then that submodule is the socle.
-/
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Order.CompactlyGenerated.Basic

namespace JacobsonConjecture

open Submodule

section Essential

variable {R M M' M'' : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']

/-- `N` is an essential submodule of `M`: every submodule meeting `N` trivially is zero
(equivalently, `N` meets every nonzero submodule). -/
def IsEssential (N : Submodule R M) : Prop :=
  ∀ L : Submodule R M, Disjoint N L → L = ⊥

variable {N N' K L : Submodule R M}

theorem IsEssential.eq_bot_of_disjoint (h : IsEssential N) (hL : Disjoint N L) : L = ⊥ :=
  h L hL

/-- `N` is essential iff it meets every nonzero submodule nontrivially. -/
theorem isEssential_iff_inf_ne_bot :
    IsEssential N ↔ ∀ L : Submodule R M, L ≠ ⊥ → N ⊓ L ≠ ⊥ := by
  refine forall_congr' fun L => ?_
  rw [disjoint_iff]
  tauto

theorem IsEssential.inf_ne_bot (h : IsEssential N) (hL : L ≠ ⊥) : N ⊓ L ≠ ⊥ :=
  isEssential_iff_inf_ne_bot.mp h L hL

theorem isEssential_top : IsEssential (⊤ : Submodule R M) := fun _ h => top_disjoint.mp h

theorem IsEssential.mono (h : IsEssential N) (hle : N ≤ N') : IsEssential N' :=
  fun L hL => h L (hL.mono_left hle)

/-- The intersection of two essential submodules is essential. -/
theorem IsEssential.inf (h : IsEssential N) (h' : IsEssential N') : IsEssential (N ⊓ N') := by
  intro L hL
  have h1 : N' ⊓ L = ⊥ := h _ (by rw [disjoint_iff, ← inf_assoc]; exact disjoint_iff.mp hL)
  exact h' L (disjoint_iff.mpr h1)

theorem isEssential_inf_iff : IsEssential (N ⊓ N') ↔ IsEssential N ∧ IsEssential N' :=
  ⟨fun h => ⟨h.mono inf_le_left, h.mono inf_le_right⟩, fun h => h.1.inf h.2⟩

/-- A finite intersection of essential submodules is essential. -/
theorem IsEssential.finset_inf {ι : Type*} {s : Finset ι} {f : ι → Submodule R M}
    (h : ∀ i ∈ s, IsEssential (f i)) : IsEssential (s.inf f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isEssential_top : IsEssential (⊤ : Submodule R M))
  | insert i s _ ih =>
    rw [Finset.inf_insert]
    exact (h i (Finset.mem_insert_self _ _)).inf
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- An essential submodule of a nonzero module is nonzero. -/
theorem IsEssential.ne_bot [Nontrivial M] (h : IsEssential N) : N ≠ ⊥ := by
  rintro rfl
  exact top_ne_bot (h ⊤ disjoint_bot_left)

/-- **Cyclic criterion**: `N` is essential iff every nonzero `x` has a nonzero multiple
`r • x ∈ N` (i.e. `N` meets every nonzero cyclic submodule). -/
theorem isEssential_iff_exists_smul :
    IsEssential N ↔ ∀ x : M, x ≠ 0 → ∃ r : R, r • x ∈ N ∧ r • x ≠ 0 := by
  constructor
  · intro h x hx
    have hspan : span R {x} ≠ ⊥ := by simpa using hx
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h.inf_ne_bot hspan)
    obtain ⟨r, rfl⟩ := mem_span_singleton.mp (mem_inf.mp hy).2
    exact ⟨r, (mem_inf.mp hy).1, hy0⟩
  · intro h
    rw [isEssential_iff_inf_ne_bot]
    intro L hL hbot
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
    obtain ⟨r, hr, hr0⟩ := h x hx0
    apply hr0
    have : r • x ∈ N ⊓ L := mem_inf.mpr ⟨hr, L.smul_mem r hx⟩
    rwa [hbot, mem_bot] at this

/-- `N` is essential iff it meets every nonzero cyclic submodule. -/
theorem isEssential_iff_inf_span_singleton_ne_bot :
    IsEssential N ↔ ∀ x : M, x ≠ 0 → N ⊓ span R {x} ≠ ⊥ := by
  constructor
  · intro h x hx
    exact h.inf_ne_bot (by simpa using hx)
  · intro h
    rw [isEssential_iff_exists_smul]
    intro x hx
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h x hx)
    obtain ⟨r, rfl⟩ := mem_span_singleton.mp (mem_inf.mp hy).2
    exact ⟨r, (mem_inf.mp hy).1, hy0⟩

/-- **Preimages** of essential submodules are essential. -/
theorem IsEssential.comap (h : IsEssential N) (f : M' →ₗ[R] M) : IsEssential (N.comap f) := by
  rw [isEssential_iff_exists_smul] at h ⊢
  intro x hx
  by_cases hfx : f x = 0
  · exact ⟨1, by simp [hfx], by simpa using hx⟩
  · obtain ⟨r, hr, hr0⟩ := h _ hfx
    refine ⟨r, by simpa using hr, fun h0 => hr0 ?_⟩
    rw [← map_smul, h0, map_zero]

/-- If `N` is essential in `M`, then `N ∩ L` is essential in `L`. -/
theorem IsEssential.comap_subtype (h : IsEssential N) (L : Submodule R M) :
    IsEssential (N.comap L.subtype) :=
  h.comap _

/-- **Transitivity**: if `K ∩ N` is essential in `N` and `N` is essential in `M`, then `K` is
essential in `M`. -/
theorem IsEssential.trans (hK : IsEssential (K.comap N.subtype)) (hN : IsEssential N) :
    IsEssential K := by
  rw [isEssential_iff_exists_smul] at hK hN ⊢
  intro x hx
  obtain ⟨r, hr, hr0⟩ := hN x hx
  obtain ⟨s, hs, hs0⟩ := hK ⟨r • x, hr⟩ (fun h0 => hr0 (congrArg Subtype.val h0))
  refine ⟨s * r, ?_, ?_⟩
  · rw [mul_smul]
    simpa using hs
  · rw [mul_smul]
    intro h0
    exact hs0 (Subtype.ext (by simpa using h0))

/-- For `K ≤ N` with `N` essential: `K` is essential in `N` iff `K` is essential in `M`. -/
theorem isEssential_comap_subtype_iff (hN : IsEssential N) :
    IsEssential (K.comap N.subtype) ↔ IsEssential K :=
  ⟨fun h => h.trans hN, fun h => h.comap _⟩

/-- **Images** of essential submodules under a monomorphism with essential range are
essential. -/
theorem IsEssential.map {K : Submodule R M'} (hK : IsEssential K) {f : M' →ₗ[R] M}
    (hf : Function.Injective f) (hr : IsEssential (LinearMap.range f)) :
    IsEssential (K.map f) := by
  rw [isEssential_iff_exists_smul] at hK hr ⊢
  intro x hx
  obtain ⟨r, hr1, hr0⟩ := hr x hx
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hr1
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hr0 (by rw [← hy, map_zero])
  obtain ⟨s, hs, hs0⟩ := hK y hy0
  refine ⟨s * r, ?_, ?_⟩
  · rw [mul_smul, ← hy, ← map_smul]
    exact mem_map_of_mem hs
  · rw [mul_smul, ← hy, ← map_smul]
    exact fun h => hs0 (hf (by rw [h, map_zero]))

/-- **Essential complements**: every submodule `N` has a submodule `K` with `N ∩ K = 0` and
`N ⊕ K` essential (take `K` maximal with `N ∩ K = 0`; Zorn). -/
theorem exists_disjoint_isEssential_sup (N : Submodule R M) :
    ∃ K : Submodule R M, Disjoint N K ∧ IsEssential (N ⊔ K) := by
  have hchain : ∀ c ⊆ {K : Submodule R M | Disjoint N K}, IsChain (· ≤ ·) c →
      ∀ y ∈ c, ∃ ub ∈ {K : Submodule R M | Disjoint N K}, ∀ z ∈ c, z ≤ ub := by
    intro c hc hch _ _
    exact ⟨sSup c, hch.directedOn.disjoint_sSup_right.mpr fun b hb => hc hb,
      fun z hz => le_sSup hz⟩
  obtain ⟨K, -, hKmax⟩ := zorn_le_nonempty₀ _ hchain ⊥ disjoint_bot_right
  refine ⟨K, hKmax.prop, fun L hL => ?_⟩
  have hdis : Disjoint N (K ⊔ L) :=
    Disjoint.disjoint_sup_right_of_disjoint_sup_left hKmax.prop hL
  have hLK : L ≤ K := le_sup_right.trans (hKmax.2 hdis le_sup_left)
  exact (hL.mono_left (le_sup_right : K ≤ N ⊔ K)).symm.eq_bot_of_le hLK

/-- An essential extension: a monomorphism with essential image. -/
def IsEssentialExtension (f : M' →ₗ[R] M) : Prop :=
  Function.Injective f ∧ IsEssential (LinearMap.range f)

theorem isEssentialExtension_subtype_iff :
    IsEssentialExtension N.subtype ↔ IsEssential N := by
  simp [IsEssentialExtension]

/-- Essential extensions compose. -/
theorem IsEssentialExtension.comp {f : M' →ₗ[R] M} {g : M'' →ₗ[R] M'}
    (hf : IsEssentialExtension f) (hg : IsEssentialExtension g) :
    IsEssentialExtension (f ∘ₗ g) :=
  ⟨hf.1.comp hg.1, by rw [LinearMap.range_comp]; exact hg.2.map hf.1 hf.2⟩

end Essential

section Socle

variable {R M M' : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']

variable (R M) in
/-- The **socle** of `M`: the sum of all simple submodules. -/
def soc : Submodule R M := sSup {m : Submodule R M | IsSimpleModule R m}

/-- Every simple submodule lies in the socle. -/
theorem le_soc (m : Submodule R M) [hm : IsSimpleModule R m] : m ≤ soc R M :=
  le_sSup (show m ∈ {m : Submodule R M | IsSimpleModule R m} from hm)

/-- The socle is semisimple. -/
instance isSemisimpleModule_soc : IsSemisimpleModule R (soc R M) := by
  rw [soc, sSup_eq_iSup]
  exact isSemisimpleModule_biSup_of_isSemisimpleModule_submodule (p := fun m => m)
    fun i (hi : IsSimpleModule R i) => by show IsSemisimpleModule R i; infer_instance

/-- Every semisimple submodule lies in the socle. -/
theorem le_soc_of_isSemisimpleModule (N : Submodule R M) [IsSemisimpleModule R N] :
    N ≤ soc R M := by
  conv_lhs => rw [← N.map_subtype_top, ← IsSemisimpleModule.sSup_simples_eq_top R N]
  rw [(Submodule.gc_map_comap N.subtype).l_sSup]
  refine iSup₂_le fun m (hm : IsSimpleModule R m) => ?_
  have : IsSimpleModule R (m.map N.subtype) :=
    .congr (m.equivMapOfInjective _ N.injective_subtype).symm
  exact le_soc _

/-- A submodule is semisimple iff it lies in the socle (the socle is the largest semisimple
submodule). -/
theorem isSemisimpleModule_iff_le_soc (N : Submodule R M) :
    IsSemisimpleModule R N ↔ N ≤ soc R M :=
  ⟨fun _ => le_soc_of_isSemisimpleModule N, fun h =>
    IsSemisimpleModule.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)⟩

theorem soc_eq_top_iff : soc R M = ⊤ ↔ IsSemisimpleModule R M :=
  sSup_simples_eq_top_iff_isSemisimpleModule

/-- Linear maps send the socle into the socle. -/
theorem map_soc_le (f : M →ₗ[R] M') : (soc R M).map f ≤ soc R M' := by
  have : IsSemisimpleModule R ((soc R M).map f) :=
    .of_surjective (f.submoduleMap (soc R M)) (f.submoduleMap_surjective _)
  exact le_soc_of_isSemisimpleModule _

/-- The socle lies in every essential submodule. -/
theorem soc_le_of_isEssential {N : Submodule R M} (h : IsEssential N) : soc R M ≤ N :=
  sSup_le fun m (hm : IsSimpleModule R m) => by
    have hat := isSimpleModule_iff_isAtom.mp hm
    rcases hat.le_iff.mp (inf_le_right : N ⊓ m ≤ m) with h0 | h1
    · exact absurd h0 (h.inf_ne_bot hat.1)
    · rw [← h1]
      exact inf_le_left

/-- In an artinian module every nonzero submodule contains a simple submodule. -/
theorem exists_isSimpleModule_le [IsArtinian R M] {L : Submodule R M} (hL : L ≠ ⊥) :
    ∃ S ≤ L, IsSimpleModule R S := by
  obtain ⟨S, hS, hSL⟩ := (eq_bot_or_exists_atom_le L).resolve_left hL
  exact ⟨S, hSL, isSimpleModule_iff_isAtom.mpr hS⟩

/-- The socle of an artinian module is essential. -/
theorem isEssential_soc [IsArtinian R M] : IsEssential (soc R M) := by
  rw [isEssential_iff_inf_ne_bot]
  intro L hL
  obtain ⟨S, hSL, hS⟩ := exists_isSimpleModule_le hL
  exact ne_bot_of_le_ne_bot (isSimpleModule_iff_isAtom.mp hS).1 (le_inf (le_soc S) hSL)

/-- If a simple submodule `S` is essential, it lies in every nonzero submodule. -/
theorem IsEssential.le_of_isSimpleModule {S : Submodule R M} [hS : IsSimpleModule R S]
    (h : IsEssential S) {L : Submodule R M} (hL : L ≠ ⊥) : S ≤ L := by
  have hat := isSimpleModule_iff_isAtom.mp hS
  rcases hat.le_iff.mp (inf_le_left : S ⊓ L ≤ S) with h0 | h1
  · exact absurd h0 (h.inf_ne_bot hL)
  · rw [← h1]
    exact inf_le_right

variable (R M) in
/-- `M` is **subdirectly irreducible**: it has an essential simple submodule (its *heart*). -/
def IsSubdirectlyIrreducible : Prop :=
  ∃ S : Submodule R M, IsSimpleModule R S ∧ IsEssential S

/-- `M` is subdirectly irreducible iff it has a smallest nonzero submodule. -/
theorem isSubdirectlyIrreducible_iff_exists_le :
    IsSubdirectlyIrreducible R M ↔
      ∃ S : Submodule R M, S ≠ ⊥ ∧ ∀ L : Submodule R M, L ≠ ⊥ → S ≤ L := by
  constructor
  · rintro ⟨S, hS, hess⟩
    exact ⟨S, (isSimpleModule_iff_isAtom.mp hS).1, fun L hL => hess.le_of_isSimpleModule hL⟩
  · rintro ⟨S, hS0, hS⟩
    refine ⟨S, isSimpleModule_iff_isAtom.mpr ⟨hS0, fun b hb => ?_⟩, ?_⟩
    · by_contra hb0
      exact absurd (hS b hb0) (not_le_of_gt hb)
    · rw [isEssential_iff_inf_ne_bot]
      intro L hL
      rw [inf_eq_left.mpr (hS L hL)]
      exact hS0

/-- The heart of a subdirectly irreducible module is its socle. -/
theorem IsSubdirectlyIrreducible.soc_eq {S : Submodule R M} [IsSimpleModule R S]
    (hS : IsEssential S) : soc R M = S :=
  le_antisymm (soc_le_of_isEssential hS) (le_soc S)

theorem IsSubdirectlyIrreducible.isSimpleModule_soc (h : IsSubdirectlyIrreducible R M) :
    IsSimpleModule R (soc R M) := by
  obtain ⟨S, hS, hess⟩ := h
  rw [IsSubdirectlyIrreducible.soc_eq hess]
  exact hS

theorem IsSubdirectlyIrreducible.isEssential_soc (h : IsSubdirectlyIrreducible R M) :
    IsEssential (soc R M) := by
  obtain ⟨S, hS, hess⟩ := h
  rw [IsSubdirectlyIrreducible.soc_eq hess]
  exact hess

/-- An artinian module is subdirectly irreducible iff its socle is simple. -/
theorem isSubdirectlyIrreducible_iff_isSimpleModule_soc [IsArtinian R M] :
    IsSubdirectlyIrreducible R M ↔ IsSimpleModule R (soc R M) :=
  ⟨fun h => h.isSimpleModule_soc, fun h => ⟨soc R M, h, isEssential_soc⟩⟩

end Socle

end JacobsonConjecture
