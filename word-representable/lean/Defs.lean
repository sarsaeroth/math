import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Semi-transitive orientations

Basic definitions for the word-representability results on planar graphs with
four triangles (see the preprint).

By Halldórsson–Kitaev–Pyatkin, a graph is word-representable if and only if it
admits a semi-transitive orientation. We do **not** formalize that equivalence;
everything here is stated for semi-transitive orientations.

* `IsOrientation G D` : `D` orients every edge of `G` in exactly one direction.
* `IsAcyclic D` : `D` has no directed cycle (`¬ TransGen D v v`).
* `IsShortcutFree D` : every directed path `v₀ → ⋯ → vₖ` with `k ≥ 3` whose ends
  are joined by the arc `v₀ → vₖ` is transitive (`List.Pairwise D`).
* `IsSemiTransitive D` = acyclic ∧ shortcut-free.
* `IsSemiTransitivelyOrientable G` : some orientation of `G` is semi-transitive.

We also define the circulation of a closed walk.
-/

namespace WRPlanar

variable {V : Type*}

/-- `D` is an orientation of `G`: arcs are edges, every edge gets a direction,
and no edge gets both. -/
structure IsOrientation (G : SimpleGraph V) (D : V → V → Prop) : Prop where
  adj : ∀ {u v}, D u v → G.Adj u v
  total : ∀ {u v}, G.Adj u v → D u v ∨ D v u
  asymm : ∀ {u v}, D u v → ¬ D v u

/-- No directed cycle. -/
def IsAcyclic (D : V → V → Prop) : Prop :=
  ∀ v, ¬ Relation.TransGen D v v

/-- Shortcut-freeness: a directed path on at least four vertices whose first
vertex has an arc to its last vertex is transitive. -/
def IsShortcutFree (D : V → V → Prop) : Prop :=
  ∀ (p : List V) (hp : p ≠ []), 4 ≤ p.length → p.IsChain D →
    D (p.head hp) (p.getLast hp) → p.Pairwise D

/-- Semi-transitive = acyclic and shortcut-free. -/
def IsSemiTransitive (D : V → V → Prop) : Prop :=
  IsAcyclic D ∧ IsShortcutFree D

/-- `G` has a semi-transitive orientation. By Halldórsson–Kitaev–Pyatkin (not
formalized here) this is equivalent to `G` being word-representable. -/
def IsSemiTransitivelyOrientable (G : SimpleGraph V) : Prop :=
  ∃ D : V → V → Prop, IsOrientation G D ∧ IsSemiTransitive D

variable {G : SimpleGraph V} {D : V → V → Prop}

theorem IsSemiTransitive.no_cycle3 (h : IsSemiTransitive D) {a b c : V}
    (hab : D a b) (hbc : D b c) (hca : D c a) : False :=
  h.1 a (.tail (.tail (.single hab) hbc) hca)

theorem IsSemiTransitive.no_cycle4 (h : IsSemiTransitive D) {a b c d : V}
    (hab : D a b) (hbc : D b c) (hcd : D c d) (hda : D d a) : False :=
  h.1 a (.tail (.tail (.tail (.single hab) hbc) hcd) hda)

/-- The four-vertex shortcut instance: a directed path `a → b → c → d` with
`a → d` forces `a → c` and `b → d`. -/
theorem IsSemiTransitive.shortcut4 (h : IsSemiTransitive D) {a b c d : V}
    (hab : D a b) (hbc : D b c) (hcd : D c d) (had : D a d) : D a c ∧ D b d := by
  have := h.2 [a, b, c, d] (by simp) (by simp) (by simp [hab, hbc, hcd]) (by simpa using had)
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at this
  exact ⟨this.1.2.1, this.2.1.2⟩

theorem IsSemiTransitive.no_shortcut4 (hD : IsOrientation G D) (h : IsSemiTransitive D)
    {a b c d : V} (hn : ¬ (G.Adj a c ∧ G.Adj b d))
    (hab : D a b) (hbc : D b c) (hcd : D c d) (had : D a d) : False := by
  obtain ⟨h1, h2⟩ := h.shortcut4 hab hbc hcd had
  exact hn ⟨hD.adj h1, hD.adj h2⟩

/-! ### Circulation of closed walks -/

/-- Sum of `f` over consecutive pairs of a list. -/
def pathSum {M : Type*} [AddCommMonoid M] (f : V → V → M) : List V → M
  | a :: b :: l => f a b + pathSum f (b :: l)
  | _ => 0

/-- Sum of `f` over consecutive pairs of a closed walk `[v₀, …, vₖ₋₁]`,
including the closing pair `(vₖ₋₁, v₀)`. -/
def cycleSum {M : Type*} [AddCommMonoid M] (f : V → V → M) : List V → M
  | [] => 0
  | a :: l => pathSum f (a :: l ++ [a])

open Classical in
/-- `+1` for a forward arc, `-1` otherwise. -/
noncomputable def arcSign (D : V → V → Prop) (u v : V) : ℤ :=
  if D u v then 1 else -1

/-- Circulation of the closed walk `[v₀, …, vₖ₋₁]`: the number of consecutive
(cyclic) pairs traversed forwards minus the number traversed backwards. -/
noncomputable def walkCirc (D : V → V → Prop) (p : List V) : ℤ :=
  cycleSum (arcSign D) p

theorem arcSign_of_pos {u v : V} (h : D u v) : arcSign D u v = 1 := by
  simp [arcSign, h]

theorem arcSign_of_neg {u v : V} (h : ¬ D u v) : arcSign D u v = -1 := by
  simp [arcSign, h]

/-- Every edge of an orientation is encoded by a Boolean. -/
theorem IsOrientation.exists_bool (hD : IsOrientation G D) {u v : V} (huv : G.Adj u v) :
    ∃ b : Bool, (D u v ↔ b = true) ∧ (D v u ↔ b = false) := by
  classical
  refine ⟨decide (D u v), by simp, ?_⟩
  rcases hD.total huv with h | h
  · simp [h, hD.asymm h]
  · simp [h, hD.asymm h]

theorem arcSign_of_iff_true {u v : V} {b : Bool} (h : D u v ↔ b = true) :
    arcSign D u v = if b then 1 else -1 := by
  cases b <;> simp_all [arcSign]

theorem arcSign_of_iff_false {u v : V} {b : Bool} (h : D u v ↔ b = false) :
    arcSign D u v = if b then -1 else 1 := by
  cases b <;> simp_all [arcSign]

end WRPlanar
