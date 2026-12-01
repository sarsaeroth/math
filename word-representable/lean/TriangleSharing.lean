import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Lemma G: the edge-sharing graph of the four triangles (combinatorial core)

Triangles are 3-element `Finset`s. Two triangles *share an edge* if they have at
least two common vertices. For a family `T : ι → Finset V`, the *edge-sharing
relation* is `sharing T i j := i ≠ j ∧ ShareEdge (T i) (T j)`.

* `sun_hasClaw`: in a 3-sun arrangement the edge-sharing relation contains `K₁,₃`.
* `not_hasClaw_of_matching`, `not_hasClaw_of_isolated`: on four indices, a relation
  that is a subgraph of a perfect matching, or has an isolated vertex, has no `K₁,₃`.
  Both properties are preserved under deleting edges (`IsSubMatching.mono`,
  `HasIsolated.mono`).
* `sharing_mono_of_fresh` (patch step, abstract): if every new triangle's vertices
  outside a set `N` of new vertices are old vertices of the corresponding old triangle,
  and distinct new triangles have no common new vertex, then edge-sharing among the
  new triangles implies edge-sharing among the old ones.
* `diamond_step`: a diamond expansion replaces the triangles of one diamond by
  `{x,a,b}, {a,b,z}` with `a, b` fresh; these share `ab` and share no edge with the
  other triangles.
* `isolated_of_fresh` (quasi-edge step): a triangle all of whose vertices are fresh
  is isolated in the edge-sharing relation.
-/

set_option linter.flexible false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

namespace WRPlanar

variable {V ι : Type*} [DecidableEq V]

/-- Two triangles share an edge. -/
def ShareEdge (T T' : Finset V) : Prop := 2 ≤ (T ∩ T').card

/-- The edge-sharing relation of a family of triangles. -/
def sharing (T : ι → Finset V) (i j : ι) : Prop := i ≠ j ∧ ShareEdge (T i) (T j)

/-- `S` contains a `K₁,₃` (on four indices: one index related to all others). -/
def HasClaw (S : Fin 4 → Fin 4 → Prop) : Prop := ∃ k, ∀ j, j ≠ k → S k j

/-- `S` is a subgraph of a perfect matching (every index related to at most one other). -/
def IsSubMatching {α : Type*} (S : α → α → Prop) : Prop := ∀ i j k, S i j → S i k → j = k

/-- `S` has an isolated vertex. -/
def HasIsolated {α : Type*} (S : α → α → Prop) : Prop := ∃ w, ∀ j, ¬ S w j ∧ ¬ S j w

theorem IsSubMatching.mono {α : Type*} {S S' : α → α → Prop} (h : ∀ i j, S' i j → S i j)
    (hS : IsSubMatching S) : IsSubMatching S' :=
  fun i j k h1 h2 => hS i j k (h _ _ h1) (h _ _ h2)

theorem HasIsolated.mono {α : Type*} {S S' : α → α → Prop} (h : ∀ i j, S' i j → S i j)
    (hS : HasIsolated S) : HasIsolated S' := by
  obtain ⟨w, hw⟩ := hS
  exact ⟨w, fun j => ⟨fun h' => (hw j).1 (h _ _ h'), fun h' => (hw j).2 (h _ _ h')⟩⟩

theorem not_hasClaw_of_matching {S : Fin 4 → Fin 4 → Prop} (hS : IsSubMatching S) :
    ¬ HasClaw S := by
  rintro ⟨k, hk⟩
  fin_cases k
  · exact absurd (hS _ 1 2 (hk 1 (by decide)) (hk 2 (by decide))) (by decide)
  · exact absurd (hS _ 0 2 (hk 0 (by decide)) (hk 2 (by decide))) (by decide)
  · exact absurd (hS _ 0 1 (hk 0 (by decide)) (hk 1 (by decide))) (by decide)
  · exact absurd (hS _ 0 1 (hk 0 (by decide)) (hk 1 (by decide))) (by decide)

theorem not_hasClaw_of_isolated {S : Fin 4 → Fin 4 → Prop} (hS : HasIsolated S) :
    ¬ HasClaw S := by
  rintro ⟨k, hk⟩
  obtain ⟨w, hw⟩ := hS
  by_cases hkw : w = k
  · subst hkw
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, j ≠ w := by
      fin_cases w
      exacts [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
    exact (hw j).1 (hk j hj)
  · exact (hw k).2 (hk w hkw)

/-- Edge-deletion monotonicity of "no claw" in the two forms of Lemma G. -/
theorem not_hasClaw_of_le {S S' : Fin 4 → Fin 4 → Prop} (h : ∀ i j, S' i j → S i j)
    (hS : IsSubMatching S ∨ HasIsolated S) : ¬ HasClaw S' := by
  rcases hS with hS | hS
  · exact not_hasClaw_of_matching (hS.mono h)
  · exact not_hasClaw_of_isolated (hS.mono h)

private theorem two_le_inter {A B : Finset V} {x y : V} (hxy : x ≠ y) (hx : x ∈ A ∩ B)
    (hy : y ∈ A ∩ B) : 2 ≤ (A ∩ B).card := by
  have hsub : ({x, y} : Finset V) ⊆ A ∩ B := by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  rwa [Finset.card_pair hxy] at this

/-- The four triangles of a 3-sun: centre `xyz`, ears `xyz′`, `yzx′`, `zxy′`. -/
def sunTriangles (x y z x' y' z' : V) : Fin 4 → Finset V :=
  ![{x, y, z}, {x, y, z'}, {y, z, x'}, {z, x, y'}]

/-- **Lemma G, first part.** In a 3-sun arrangement the centre shares an edge with
each ear, so the edge-sharing relation contains `K₁,₃`. -/
theorem sun_hasClaw {x y z x' y' z' : V} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    HasClaw (sharing (sunTriangles x y z x' y' z')) := by
  refine ⟨0, fun j hj => ⟨Ne.symm hj, ?_⟩⟩
  fin_cases j
  · exact absurd rfl hj
  · exact two_le_inter hxy (by simp [sunTriangles]) (by simp [sunTriangles])
  · exact two_le_inter hyz (by simp [sunTriangles]) (by simp [sunTriangles])
  · exact two_le_inter hzx (by simp [sunTriangles]) (by simp [sunTriangles])

/-- **Patch step (abstract).** Let `N` be the new vertices. If every vertex of a new
triangle `T' i` outside `N` lies in the old triangle `T i`, and distinct new triangles
have no common vertex in `N`, then `T' i, T' j` sharing an edge implies that `T i, T j`
do. (In the paper: `vxy ↦ z′xy` with distinct fresh tips; triangles avoiding `v`
are unchanged.) -/
theorem sharing_mono_of_fresh {T T' : ι → Finset V} {N : Set V}
    (hold : ∀ i, ∀ u ∈ T' i, u ∉ N → u ∈ T i)
    (hdisj : ∀ i j, i ≠ j → ∀ u ∈ T' i, u ∈ T' j → u ∉ N) :
    ∀ i j, sharing T' i j → sharing T i j := by
  rintro i j ⟨hij, h⟩
  refine ⟨hij, le_trans h (Finset.card_le_card ?_)⟩
  intro u hu
  rw [Finset.mem_inter] at hu ⊢
  have hN := hdisj i j hij u hu.1 hu.2
  exact ⟨hold i u hu.1 hN, hold j u hu.2 hN⟩

/-- **Lemma G, patch case.** If the old edge-sharing relation is a subgraph of a
perfect matching or has an isolated vertex, the patched one has no `K₁,₃`. -/
theorem patch_not_hasClaw {T T' : Fin 4 → Finset V} {N : Set V}
    (hold : ∀ i, ∀ u ∈ T' i, u ∉ N → u ∈ T i)
    (hdisj : ∀ i j, i ≠ j → ∀ u ∈ T' i, u ∈ T' j → u ∉ N)
    (hS : IsSubMatching (sharing T) ∨ HasIsolated (sharing T)) :
    ¬ HasClaw (sharing T') :=
  not_hasClaw_of_le (sharing_mono_of_fresh hold hdisj) hS

/-- **Quasi-edge step.** A triangle whose vertices lie in no other triangle is
isolated in the edge-sharing relation. -/
theorem isolated_of_fresh {T : ι → Finset V} (i : ι)
    (hfresh : ∀ j, j ≠ i → ∀ u ∈ T i, u ∉ T j) : HasIsolated (sharing T) := by
  refine ⟨i, fun j => ⟨?_, ?_⟩⟩
  · rintro ⟨hij, h⟩
    have : T i ∩ T j = ∅ := by
      ext u; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      exact hfresh j (Ne.symm hij) u
    simp [ShareEdge, this] at h
  · rintro ⟨hij, h⟩
    have : T j ∩ T i = ∅ := by
      ext u; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      exact fun hj hi => hfresh j hij u hi hj
    simp [ShareEdge, this] at h

/-- **Diamond-expansion step.** Indices `0, 1` carry the new triangles `{x,a,b}` and
`{a,b,z}` (`a ≠ b`), indices `2, 3` the surviving old triangles, which avoid `a, b`.
Then `0` and `1` share an edge and neither shares an edge with `2` or `3`; the pair
`2, 3` is unchanged. In particular, if `T 2, T 3` share an edge, the edge-sharing
relation is the perfect matching `{01, 23}`. -/
theorem diamond_step {T : Fin 4 → Finset V} {x z a b : V} (hab : a ≠ b)
    (h0 : T 0 = {x, a, b}) (h1 : T 1 = {a, b, z})
    (hfresh : ∀ j, j = 2 ∨ j = 3 → a ∉ T j ∧ b ∉ T j) :
    sharing T 0 1 ∧ ∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → ¬ sharing T i j := by
  refine ⟨⟨by decide, two_le_inter hab (by simp [h0, h1]) (by simp [h0, h1])⟩, ?_⟩
  rintro i j hi hj ⟨-, h⟩
  obtain ⟨ha, hb⟩ := hfresh j hj
  have hsub : T i ∩ T j ⊆ {if i = 0 then x else z} := by
    intro u hu
    rw [Finset.mem_inter] at hu
    rcases hi with rfl | rfl
    · rw [h0] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with ⟨rfl | rfl | rfl, hu⟩
      · simp
      · exact (ha hu).elim
      · exact (hb hu).elim
    · rw [h1] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with ⟨rfl | rfl | rfl, hu⟩
      · exact (ha hu).elim
      · exact (hb hu).elim
      · simp
  have := Finset.card_le_card hsub
  unfold ShareEdge at h
  simp at this; omega

end WRPlanar
