import Defs

/-!
# Lemma 1: induced 4-cycles have circulation 0

In a semi-transitive orientation every induced 4-cycle `a b c d` has
circulation `0`: circulation `±4` is a directed cycle, and `±2` is a directed
3-path plus its closing arc, which is a shortcut because the path's two ends at
distance 2 on the cycle are non-adjacent.
-/

namespace WRPlanar

variable {V : Type*} (G : SimpleGraph V)

/-- `a b c d` is an induced 4-cycle of `G`. -/
structure IsInducedFourCycle (a b c d : V) : Prop where
  ab : G.Adj a b
  bc : G.Adj b c
  cd : G.Adj c d
  da : G.Adj d a
  nac : ¬ G.Adj a c
  nbd : ¬ G.Adj b d

variable {G} {D : V → V → Prop}

theorem walkCirc_four (a b c d : V) :
    walkCirc D [a, b, c, d] = arcSign D a b + arcSign D b c + arcSign D c d + arcSign D d a := by
  simp [walkCirc, cycleSum, pathSum]; ring

/-- The Boolean core of Lemma 1. -/
private theorem four_bool : ∀ x y z w : Bool,
    ¬ (x = true ∧ y = true ∧ z = true ∧ w = true) →
    ¬ (x = false ∧ y = false ∧ z = false ∧ w = false) →
    -- shortcut a→b→c→d, a→d  (and its three rotations, both directions)
    ¬ (x = true ∧ y = true ∧ z = true ∧ w = false) →
    ¬ (y = true ∧ z = true ∧ w = true ∧ x = false) →
    ¬ (z = true ∧ w = true ∧ x = true ∧ y = false) →
    ¬ (w = true ∧ x = true ∧ y = true ∧ z = false) →
    ¬ (x = false ∧ y = false ∧ z = false ∧ w = true) →
    ¬ (y = false ∧ z = false ∧ w = false ∧ x = true) →
    ¬ (z = false ∧ w = false ∧ x = false ∧ y = true) →
    ¬ (w = false ∧ x = false ∧ y = false ∧ z = true) →
    ((if x then 1 else -1) + (if y then 1 else -1) + (if z then 1 else -1) +
      (if w then 1 else -1) : ℤ) = 0 := by
  intro x y z w
  cases x <;> cases y <;> cases z <;> cases w <;> simp

/-- **Lemma 1.** In a semi-transitive orientation, every induced 4-cycle has
circulation `0`. -/
theorem walkCirc_inducedFourCycle (hD : IsOrientation G D) (hst : IsSemiTransitive D)
    {a b c d : V} (hC : IsInducedFourCycle G a b c d) :
    walkCirc D [a, b, c, d] = 0 := by
  obtain ⟨x, ex, ex'⟩ := hD.exists_bool hC.ab
  obtain ⟨y, ey, ey'⟩ := hD.exists_bool hC.bc
  obtain ⟨z, ez, ez'⟩ := hD.exists_bool hC.cd
  obtain ⟨w, ew, ew'⟩ := hD.exists_bool hC.da
  have nac : ¬ (G.Adj a c ∧ G.Adj b d) := fun h => hC.nac h.1
  have nbd : ¬ (G.Adj b d ∧ G.Adj c a) := fun h => hC.nbd h.1
  have nca : ¬ (G.Adj c a ∧ G.Adj d b) := fun h => hC.nac h.1.symm
  have ndb : ¬ (G.Adj d b ∧ G.Adj a c) := fun h => hC.nbd h.1.symm
  have nac' : ¬ (G.Adj a c ∧ G.Adj d b) := fun h => hC.nac h.1
  have nbd' : ¬ (G.Adj b d ∧ G.Adj a c) := fun h => hC.nbd h.1
  have nca' : ¬ (G.Adj c a ∧ G.Adj b d) := fun h => hC.nac h.1.symm
  have ndb' : ¬ (G.Adj d b ∧ G.Adj c a) := fun h => hC.nbd h.1.symm
  rw [walkCirc_four, arcSign_of_iff_true ex, arcSign_of_iff_true ey,
    arcSign_of_iff_true ez, arcSign_of_iff_true ew]
  refine four_bool x y z w ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨h1, h2, h3, h4⟩
    exact hst.no_cycle4 (ex.2 h1) (ey.2 h2) (ez.2 h3) (ew.2 h4)
  · rintro ⟨h1, h2, h3, h4⟩
    exact hst.no_cycle4 (ew'.2 h4) (ez'.2 h3) (ey'.2 h2) (ex'.2 h1)
  · rintro ⟨h1, h2, h3, h4⟩
    exact hst.no_shortcut4 hD nac (ex.2 h1) (ey.2 h2) (ez.2 h3) (ew'.2 h4)
  · rintro ⟨h1, h2, h3, h4⟩
    exact hst.no_shortcut4 hD nbd (ey.2 h1) (ez.2 h2) (ew.2 h3) (ex'.2 h4)
  · rintro ⟨h1, h2, h3, h4⟩
    exact hst.no_shortcut4 hD nca (ez.2 h1) (ew.2 h2) (ex.2 h3) (ey'.2 h4)
  · rintro ⟨h1, h2, h3, h4⟩
    exact hst.no_shortcut4 hD ndb (ew.2 h1) (ex.2 h2) (ey.2 h3) (ez'.2 h4)
  -- reversed direction: d→c→b→a with d→a
  · rintro ⟨h1, h2, h3, h4⟩
    exact hst.no_shortcut4 hD ndb' (ez'.2 h3) (ey'.2 h2) (ex'.2 h1) (ew.2 h4)
  · rintro ⟨h1, h2, h3, h4⟩
    exact hst.no_shortcut4 hD nac' (ew'.2 h3) (ez'.2 h2) (ey'.2 h1) (ex.2 h4)
  · rintro ⟨h1, h2, h3, h4⟩
    exact hst.no_shortcut4 hD nbd' (ex'.2 h3) (ew'.2 h2) (ez'.2 h1) (ey.2 h4)
  · rintro ⟨h1, h2, h3, h4⟩
    exact hst.no_shortcut4 hD nca' (ey'.2 h3) (ex'.2 h2) (ew'.2 h1) (ez.2 h4)

end WRPlanar
