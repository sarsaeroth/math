/-
Copyright: see repository README.

# Uniform submodules and finite uniform (Goldie) dimension

* `IsUniform U`: `U ≠ 0` and any two nonzero submodules of `U` meet nontrivially
  (equivalently, every nonzero submodule of `U` is essential in `U`: `isUniform_iff_isEssential`).
* `exists_isUniform_le`: in a noetherian module every nonzero submodule contains a uniform
  submodule.
* `exists_finset_isUniform_isEssential`: a noetherian module contains a finite independent
  family of uniform submodules whose sum is essential (finite uniform dimension, existence part).
* `sSupIndep_finite`, `finite_ne_bot_of_iSupIndep`: independent families of submodules of a
  noetherian module are finite.
-/
import Essential
import Mathlib.RingTheory.Noetherian.Basic

namespace JacobsonConjecture

open Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- `U` is a **uniform** submodule: `U ≠ 0` and any two nonzero submodules of `U` intersect
nontrivially. (`IsUniform (⊤ : Submodule R M)` says the module `M` is uniform.) -/
def IsUniform (U : Submodule R M) : Prop :=
  U ≠ ⊥ ∧ ∀ A B : Submodule R M, A ≤ U → B ≤ U → A ≠ ⊥ → B ≠ ⊥ → A ⊓ B ≠ ⊥

variable {U V : Submodule R M}

theorem IsUniform.ne_bot (h : IsUniform U) : U ≠ ⊥ := h.1

theorem IsUniform.inf_ne_bot (h : IsUniform U) {A B : Submodule R M} (hA : A ≤ U) (hB : B ≤ U)
    (hA0 : A ≠ ⊥) (hB0 : B ≠ ⊥) : A ⊓ B ≠ ⊥ :=
  h.2 A B hA hB hA0 hB0

/-- Nonzero submodules of uniform submodules are uniform. -/
theorem IsUniform.mono (h : IsUniform U) (hVU : V ≤ U) (hV : V ≠ ⊥) : IsUniform V :=
  ⟨hV, fun A B hA hB => h.2 A B (hA.trans hVU) (hB.trans hVU)⟩

/-- Simple submodules are uniform. -/
theorem isUniform_of_isSimpleModule (U : Submodule R M) [hU : IsSimpleModule R U] :
    IsUniform U := by
  have hat := isSimpleModule_iff_isAtom.mp hU
  refine ⟨hat.1, fun A B hA hB hA0 hB0 => ?_⟩
  rw [(hat.le_iff.mp hA).resolve_left hA0, (hat.le_iff.mp hB).resolve_left hB0, inf_idem]
  exact hat.1

/-- `U` is uniform iff `U ≠ 0` and every nonzero submodule `A ≤ U` is essential in `U`. -/
theorem isUniform_iff_isEssential :
    IsUniform U ↔ U ≠ ⊥ ∧ ∀ A : Submodule R M, A ≤ U → A ≠ ⊥ → IsEssential (A.comap U.subtype) := by
  constructor
  · rintro ⟨hU0, hU⟩
    refine ⟨hU0, fun A hAU hA0 => ?_⟩
    rw [isEssential_iff_exists_smul]
    intro x hx
    have hx' : (x : M) ≠ 0 := fun h => hx (Subtype.ext h)
    have hspan : span R {(x : M)} ≤ U := (span_singleton_le_iff_mem _ _).mpr x.2
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (hU A _ hAU hspan hA0 (by simpa using hx'))
    obtain ⟨r, rfl⟩ := mem_span_singleton.mp (mem_inf.mp hy).2
    refine ⟨r, by simpa using (mem_inf.mp hy).1, fun h => hy0 ?_⟩
    simpa using congrArg Subtype.val h
  · rintro ⟨hU0, hU⟩
    refine ⟨hU0, fun A B hAU hBU hA0 hB0 hAB => ?_⟩
    obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB0
    have h := (isEssential_iff_exists_smul.mp (hU A hAU hA0)) ⟨b, hBU hb⟩
      (fun h => hb0 (congrArg Subtype.val h))
    obtain ⟨r, hr, hr0⟩ := h
    have hmem : r • b ∈ A ⊓ B := mem_inf.mpr ⟨by simpa using hr, B.smul_mem r hb⟩
    rw [hAB, mem_bot] at hmem
    exact hr0 (Subtype.ext (by simpa using hmem))

/-- In a uniform submodule `U`, every nonzero submodule is essential in `U`. -/
theorem IsUniform.isEssential (h : IsUniform U) {A : Submodule R M} (hAU : A ≤ U)
    (hA0 : A ≠ ⊥) : IsEssential (A.comap U.subtype) :=
  (isUniform_iff_isEssential.mp h).2 A hAU hA0

/-- **Every nonzero submodule of a noetherian module contains a uniform submodule.**
Otherwise one could split off nonzero summands forever, producing a strictly increasing chain
`A₀ ⊂ A₀ ⊕ A₁ ⊂ ⋯`. -/
theorem exists_isUniform_le [IsNoetherian R M] {N : Submodule R M} (hN : N ≠ ⊥) :
    ∃ U ≤ N, IsUniform U := by
  by_contra hcon
  push Not at hcon
  have split : ∀ B : {B : Submodule R M // B ≤ N ∧ B ≠ ⊥}, ∃ A B' : Submodule R M,
      A ≤ B.1 ∧ B' ≤ B.1 ∧ A ≠ ⊥ ∧ B' ≠ ⊥ ∧ A ⊓ B' = ⊥ := by
    rintro ⟨B, hBN, hB0⟩
    by_contra hno
    push Not at hno
    exact hcon B hBN ⟨hB0, hno⟩
  choose a b haB hbB ha0 hb0 hab using split
  let T := {B : Submodule R M // B ≤ N ∧ B ≠ ⊥}
  let nxt : T → T := fun B => ⟨b B, (hbB B).trans B.2.1, hb0 B⟩
  let s : ℕ → T := fun n => Nat.rec ⟨N, le_rfl, hN⟩ (fun _ B => nxt B) n
  let C : ℕ → Submodule R M := fun n => Nat.rec ⊥ (fun k c => c ⊔ a (s k)) n
  have hs : ∀ n, s (n + 1) = nxt (s n) := fun n => rfl
  have hC : ∀ n, C (n + 1) = C n ⊔ a (s n) := fun n => rfl
  have hdis : ∀ n, Disjoint (C n) (s n).1 := by
    intro n
    induction n with
    | zero => exact disjoint_bot_left
    | succ n ih =>
      rw [hC, hs]
      show Disjoint (C n ⊔ a (s n)) (b (s n))
      refine Disjoint.disjoint_sup_left_of_disjoint_sup_right (disjoint_iff.mpr (hab (s n))) ?_
      exact ih.mono_right (sup_le (haB (s n)) (hbB (s n)))
  have hlt : ∀ n, C n < C (n + 1) := by
    intro n
    rw [hC]
    refine lt_of_le_of_ne le_sup_left fun heq => ha0 (s n) ?_
    have hle : a (s n) ≤ C n := heq ▸ le_sup_right
    exact disjoint_self.mp ((hdis n).mono hle (haB (s n)))
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance
    ⟨C, monotone_nat_of_le_succ fun n => (hlt n).le⟩
  exact (hlt n).ne (hn (n + 1) (Nat.le_succ n))

/-- A nonzero noetherian module contains a uniform submodule. -/
theorem exists_isUniform [IsNoetherian R M] [Nontrivial M] : ∃ U : Submodule R M, IsUniform U :=
  let ⟨U, _, hU⟩ := exists_isUniform_le (bot_ne_top.symm : (⊤ : Submodule R M) ≠ ⊥)
  ⟨U, hU⟩

/-- **Finite uniform dimension (existence)**: a noetherian module contains a finite independent
family of uniform submodules whose sum is essential. -/
theorem exists_finset_isUniform_isEssential [IsNoetherian R M] :
    ∃ s : Finset (Submodule R M), s.SupIndep id ∧ (∀ U ∈ s, IsUniform U) ∧
      IsEssential (s.sup id) := by
  classical
  let S : Set (Submodule R M) := {K | ∃ s : Finset (Submodule R M),
    s.SupIndep id ∧ (∀ U ∈ s, IsUniform U) ∧ s.sup id = K}
  have hne : S.Nonempty := ⟨⊥, ∅, Finset.supIndep_empty _, by simp, by simp⟩
  obtain ⟨K, ⟨s, hind, hunif, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr inferInstance S hne
  refine ⟨s, hind, hunif, fun L hL => ?_⟩
  by_contra hL0
  obtain ⟨U, hUL, hU⟩ := exists_isUniform_le hL0
  have hdis : Disjoint U (s.sup id) := hL.symm.mono_left hUL
  have hunif' : ∀ V ∈ insert U s, IsUniform V := by
    intro V hV
    rcases Finset.mem_insert.mp hV with rfl | hV
    · exact hU
    · exact hunif V hV
  have hlt : s.sup id < (insert U s).sup id := by
    rw [Finset.sup_insert]
    refine lt_of_le_of_ne le_sup_right fun heq => hU.ne_bot ?_
    exact hdis.eq_bot_of_le (le_sup_left.trans heq.symm.le)
  exact hmax _ ⟨insert U s, hind.insert hdis, hunif', rfl⟩ hlt

/-- In a noetherian module, every independent set of submodules is finite. -/
theorem sSupIndep_finite [IsNoetherian R M] {s : Set (Submodule R M)} (h : sSupIndep s) :
    s.Finite :=
  WellFoundedGT.finite_of_sSupIndep h

/-- In a noetherian module, an independent family of submodules has only finitely many nonzero
members. -/
theorem finite_ne_bot_of_iSupIndep [IsNoetherian R M] {ι : Type*} {N : ι → Submodule R M}
    (h : iSupIndep N) : Set.Finite {i | N i ≠ ⊥} :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep h

end JacobsonConjecture
