import Circulation
import Mathlib.Data.Set.Card

/-!
# Proposition 5: a 3-sun quadrangulation with at most five triangles

Preprint, Theorem 6.1 (obstruction direction): if a graph `G` with at most five
triangles contains a 3-sun quadrangulation `Q`, then `G` is not word-representable.

Proof structure (formalized here):

* `walkCirc_sunHex` (in `SunLemma`): Lemma 2 needs only `s m t` a triangle, the tips
  adjacent to their base vertices, and each tip non-adjacent to the opposite central
  vertex.
* `edge_in_two_triangles`: if an edge `ab` has two distinct common neighbours and is not
  contained in any of the four sun triangles, `G` has two triangles outside the sun's four.
* With at most five triangles, therefore: `p ≁ t`, `q ≁ s`, `w ≁ m` (each such edge lies in
  two triangles, e.g. `pts`, `ptm`), and every 4-cycle whose diagonals are not edges of the
  four sun triangles is induced (a chord lies in two triangles).
* The circulation theorem then applies.

What is *not* formalized: that the hexagon of a 3-sun quadrangulation is, as a 1-chain,
the sum of its (oriented) inner 4-faces. This is the boundary formula for a disk; we take
it as the hypothesis `hchain` (an integer combination of 4-cycle chains), exactly as in
`not_semiTransitivelyOrientable_of_sun_combination`. The face 4-cycles of a patch have
diagonals that are non-edges of `Q`, so they satisfy `hCdiag`.

Triangles are 3-element `Finset`s; "at most five triangles" is `encard ≤ 5` of the set of
triangles (so infinitely many triangles is excluded).
-/

set_option linter.flexible false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

namespace WRPlanar

open Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- `T` is (the vertex set of) a triangle of `G`. -/
def IsTriangle (T : Finset V) : Prop :=
  ∃ a b c, T = {a, b, c} ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj a c

/-- The four triangles of a 3-sun: the central `s m t` and the ears `p s m`, `q m t`,
`w t s`. -/
def sunTriangleSet (s m t p q w : V) : Finset (Finset V) :=
  {{s, m, t}, {p, s, m}, {q, m, t}, {w, t, s}}

/-- `G` has at most one triangle outside the family `𝒯`. -/
def AtMostOneExtraTriangle (𝒯 : Finset (Finset V)) : Prop :=
  ∀ T₁ T₂, IsTriangle G T₁ → IsTriangle G T₂ → T₁ ∉ 𝒯 → T₂ ∉ 𝒯 → T₁ = T₂

/-- The positive part of a 3-sun: central triangle `s m t`, tip `p` on `sm`, `q` on `mt`,
`w` on `ts`. No non-adjacency is assumed. -/
structure IsSunFrame (s m t p q w : V) : Prop where
  sm : G.Adj s m
  mt : G.Adj m t
  ts : G.Adj t s
  ps : G.Adj p s
  pm : G.Adj p m
  qm : G.Adj q m
  qt : G.Adj q t
  wt : G.Adj w t
  ws : G.Adj w s

variable {G}

theorem isTriangle_of_adj {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    IsTriangle G {a, b, c} :=
  ⟨a, b, c, rfl, hab, hbc, hac⟩

/-- An edge `ab` with two distinct common neighbours, not contained in any triangle of `𝒯`,
gives two distinct triangles outside `𝒯`. -/
theorem edge_in_two_triangles {𝒯 : Finset (Finset V)} (h1 : AtMostOneExtraTriangle G 𝒯)
    {a b x y : V} (hab : G.Adj a b) (hax : G.Adj a x) (hbx : G.Adj b x) (hay : G.Adj a y)
    (hby : G.Adj b y) (hxy : x ≠ y) (hT : ∀ T ∈ 𝒯, ¬ (a ∈ T ∧ b ∈ T)) : False := by
  have e := h1 {a, b, x} {a, b, y} (isTriangle_of_adj hab hbx hax)
    (isTriangle_of_adj hab hby hay) (fun h => hT _ h (by simp)) (fun h => hT _ h (by simp))
  have : x ∈ ({a, b, y} : Finset V) := e ▸ (by simp)
  simp only [mem_insert, mem_singleton] at this
  rcases this with rfl | rfl | rfl
  · exact hax.ne rfl
  · exact hbx.ne rfl
  · exact hxy rfl

/-- At most five triangles, four of which are the sun's (and these four are distinct),
means at most one triangle outside the sun's four. -/
theorem atMostOneExtra_of_encard {𝒯 : Finset (Finset V)} (h𝒯 : ∀ T ∈ 𝒯, IsTriangle G T)
    (hcard : 𝒯.card = 4) (h5 : {T | IsTriangle G T}.encard ≤ 5) :
    AtMostOneExtraTriangle G 𝒯 := by
  intro T₁ T₂ h1 h2 n1 n2
  by_contra hne
  have hsub : ((insert T₁ (insert T₂ 𝒯) : Finset (Finset V)) : Set (Finset V)) ⊆
      {T | IsTriangle G T} := by
    intro T hT
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hT
    rcases hT with rfl | rfl | hT
    · exact h1
    · exact h2
    · exact h𝒯 T hT
  have hc : (insert T₁ (insert T₂ 𝒯)).card = 6 := by
    rw [card_insert_of_notMem (by simp [hne, n1]), card_insert_of_notMem n2, hcard]
  have := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard, hc] at this
  have := this.trans h5
  norm_num at this

section
variable {s m t p q w : V} (hF : IsSunFrame G s m t p q w)
  (hdist : [s, m, t, p, q, w].Nodup)
include hF hdist

omit hF in
theorem sunTriangles_card : (sunTriangleSet s m t p q w).card = 4 := by
  have hd := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hd
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9⟩, ⟨h10, h11, h12⟩, ⟨h13, h14⟩, h15⟩ := hd
  have ne : ∀ {T₁ T₂ : Finset V} (u : V), u ∈ T₁ → u ∉ T₂ → T₁ ≠ T₂ :=
    fun u h h' e => h' (e ▸ h)
  unfold sunTriangleSet
  rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
  · exact ne q (by simp) (by simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7, Ne.symm h8, Ne.symm h9, Ne.symm h10, Ne.symm h11, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15])
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ne p (by simp) (by simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7, Ne.symm h8, Ne.symm h9, Ne.symm h10, Ne.symm h11, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15]),
      ne p (by simp) (by simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7, Ne.symm h8, Ne.symm h9, Ne.symm h10, Ne.symm h11, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15])⟩
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ne t (by simp) (by simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7, Ne.symm h8, Ne.symm h9, Ne.symm h10, Ne.symm h11, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15]), ne s (by simp) (by simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7, Ne.symm h8, Ne.symm h9, Ne.symm h10, Ne.symm h11, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15]),
      ne m (by simp) (by simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7, Ne.symm h8, Ne.symm h9, Ne.symm h10, Ne.symm h11, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15])⟩

omit hdist in
theorem sunTriangles_isTriangle : ∀ T ∈ sunTriangleSet s m t p q w, IsTriangle G T := by
  intro T hT
  simp only [sunTriangleSet, mem_insert, mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · exact isTriangle_of_adj hF.sm hF.mt hF.ts.symm
  · exact isTriangle_of_adj hF.ps hF.sm hF.pm
  · exact isTriangle_of_adj hF.qm hF.mt hF.qt
  · exact isTriangle_of_adj hF.wt hF.ts hF.ws

/-- With at most one triangle beyond the sun's four, each tip is non-adjacent to the
opposite central vertex: the frame satisfies the weak 3-sun hypotheses. -/
theorem IsSunFrame.toSunHex (hone : AtMostOneExtraTriangle G (sunTriangleSet s m t p q w)) :
    IsSunHex G s m t p q w := by
  have hd := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hd
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9⟩, ⟨h10, h11, h12⟩, ⟨h13, h14⟩, h15⟩ := hd
  refine ⟨hF.sm, hF.mt, hF.ts, hF.ps, hF.pm, hF.qm, hF.qt, hF.wt, hF.ws, ?_, ?_, ?_⟩
  · -- `p t` would lie in the triangles `p t s` and `p t m`
    intro hpt
    refine edge_in_two_triangles hone hpt hF.ps hF.ts hF.pm hF.mt.symm h1 ?_
    intro T hT
    simp only [sunTriangleSet, mem_insert, mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl <;>
      simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7, Ne.symm h8, Ne.symm h9, Ne.symm h10, Ne.symm h11, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15]
  · intro hqs
    refine edge_in_two_triangles hone hqs hF.qm hF.sm hF.qt hF.ts.symm h6 ?_
    intro T hT
    simp only [sunTriangleSet, mem_insert, mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl <;>
      simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7, Ne.symm h8, Ne.symm h9, Ne.symm h10, Ne.symm h11, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15]
  · intro hwm
    refine edge_in_two_triangles hone hwm hF.ws hF.sm.symm hF.wt hF.mt h2 ?_
    intro T hT
    simp only [sunTriangleSet, mem_insert, mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl <;>
      simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7, Ne.symm h8, Ne.symm h9, Ne.symm h10, Ne.symm h11, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15]

end

/-- With at most one triangle beyond a family `𝒯`, a 4-cycle whose two diagonals are not
contained in any triangle of `𝒯` is induced. -/
theorem inducedFourCycle_of_atMostOne {𝒯 : Finset (Finset V)}
    (h1 : AtMostOneExtraTriangle G 𝒯) {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d)
    (hT : ∀ T ∈ 𝒯, ¬ (a ∈ T ∧ c ∈ T) ∧ ¬ (b ∈ T ∧ d ∈ T)) :
    IsInducedFourCycle G a b c d where
  ab := hab
  bc := hbc
  cd := hcd
  da := hda
  nac h := edge_in_two_triangles h1 h hab hbc.symm hda.symm hcd hbd (fun T hT' => (hT T hT').1)
  nbd h := edge_in_two_triangles h1 h hbc hcd.symm hab.symm hda (Ne.symm hac) (fun T hT' => (hT T hT').2)

/-- **Proposition 5.** Let `G` have at most five triangles and contain a 3-sun frame
(`s m t` a triangle, tips `p, q, w` on `sm, mt, ts`; six distinct vertices). Suppose the
hexagon `s p m q t w` is, as a 1-chain, an integer combination of the chains of 4-cycles
`C i` of `G` whose diagonals are not edges of the four sun triangles (the inner faces of
the quadrangulation). Then `G` has no semi-transitive orientation. -/
theorem prop5_not_semiTransitivelyOrientable [Fintype V]
    {s m t p q w : V} (hF : IsSunFrame G s m t p q w) (hdist : [s, m, t, p, q, w].Nodup)
    (h5 : {T | IsTriangle G T}.encard ≤ 5)
    {ι : Type*} [Fintype ι] (C : ι → Fin 4 → V)
    (hCadj : ∀ i, G.Adj (C i 0) (C i 1) ∧ G.Adj (C i 1) (C i 2) ∧ G.Adj (C i 2) (C i 3) ∧
      G.Adj (C i 3) (C i 0))
    (hCne : ∀ i, C i 0 ≠ C i 2 ∧ C i 1 ≠ C i 3)
    (hCdiag : ∀ i, ∀ T ∈ sunTriangleSet s m t p q w,
      ¬ (C i 0 ∈ T ∧ C i 2 ∈ T) ∧ ¬ (C i 1 ∈ T ∧ C i 3 ∈ T))
    (n : ι → ℤ)
    (hchain : walkChain [s, p, m, q, t, w] =
      ∑ i, n i • walkChain [C i 0, C i 1, C i 2, C i 3]) :
    ¬ IsSemiTransitivelyOrientable G := by
  have h1 := atMostOneExtra_of_encard (sunTriangles_isTriangle hF)
    (sunTriangles_card hdist) h5
  refine not_semiTransitivelyOrientable_of_sunHex_combination (hF.toSunHex hdist h1) C
    (fun i => ?_) n hchain
  obtain ⟨a1, a2, a3, a4⟩ := hCadj i
  exact inducedFourCycle_of_atMostOne h1 a1 a2 a3 a4 (hCne i).1 (hCne i).2 (hCdiag i)

end WRPlanar
