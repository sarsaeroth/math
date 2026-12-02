import ColourOrder
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Good colourings: basic facts

* `IsK4Free G` : no four pairwise adjacent vertices (equivalent to Mathlib's
  `G.CliqueFree 4`, see `isK4Free_iff_cliqueFree`).
* `NoRainbowCycle G c` : no 4-cycle coloured `0,1,2,3` in this cyclic order.
  For `K₄`-free graphs this is the same as `IsGoodColouring G c`.
* Monotonicity: properness, `K₄`-freeness and (for `K₄`-free hosts) goodness pass to
  subgraphs ("being good is inherited by `K₄`-free subgraphs").
-/

set_option linter.flexible false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

namespace WRPlanar

variable {V : Type*} (G : SimpleGraph V)

/-- `G` contains no `K₄`. -/
def IsK4Free : Prop :=
  ∀ a b c d : V, G.Adj a b → G.Adj a c → G.Adj a d → G.Adj b c → G.Adj b d → G.Adj c d → False

/-- No 4-cycle of `G` is coloured `0,1,2,3` in cyclic order. -/
def NoRainbowCycle (c : V → Fin 4) : Prop :=
  ∀ a b c' d, G.Adj a b → G.Adj b c' → G.Adj c' d → G.Adj d a →
    c a = 0 → c b = 1 → c c' = 2 → c d = 3 → False

variable {G} {H : SimpleGraph V} {c : V → Fin 4}

theorem NoRainbowCycle.isGood (h : NoRainbowCycle G c) : IsGoodColouring G c :=
  fun a b c' d h1 h2 h3 h4 e1 e2 e3 e4 => (h a b c' d h1 h2 h3 h4 e1 e2 e3 e4).elim

theorem IsGoodColouring.noRainbow (hK : IsK4Free G) (h : IsGoodColouring G c) :
    NoRainbowCycle G c := by
  intro a b c' d h1 h2 h3 h4 e1 e2 e3 e4
  obtain ⟨hac, hbd⟩ := h a b c' d h1 h2 h3 h4 e1 e2 e3 e4
  exact hK a b c' d h1 hac h4.symm h2 hbd h3

/-- For `K₄`-free graphs, good = no 4-cycle coloured `0,1,2,3` in cyclic order. -/
theorem isGood_iff_noRainbow (hK : IsK4Free G) : IsGoodColouring G c ↔ NoRainbowCycle G c :=
  ⟨IsGoodColouring.noRainbow hK, NoRainbowCycle.isGood⟩

theorem IsK4Free.mono (hHG : H ≤ G) (hK : IsK4Free G) : IsK4Free H :=
  fun a b c d h1 h2 h3 h4 h5 h6 => hK a b c d (hHG h1) (hHG h2) (hHG h3) (hHG h4) (hHG h5) (hHG h6)

theorem NoRainbowCycle.mono (hHG : H ≤ G) (h : NoRainbowCycle G c) : NoRainbowCycle H c :=
  fun a b c' d h1 h2 h3 h4 => h a b c' d (hHG h1) (hHG h2) (hHG h3) (hHG h4)

theorem IsProperColouring.mono (hHG : H ≤ G) (h : IsProperColouring G c) :
    IsProperColouring H c :=
  fun huv => h (hHG huv)

/-- A colouring avoiding some colour (e.g. a 3-colouring) is good: no 4-cycle is
coloured `0,1,2,3`. -/
theorem isGood_of_avoids {k : Fin 4} (h : ∀ v, c v ≠ k) : IsGoodColouring G c := by
  intro a b c' d _ _ _ _ e1 e2 e3 e4
  exfalso
  have := h a; have := h b; have := h c'; have := h d
  fin_cases k <;> simp_all

/-- Being good is inherited by subgraphs of a `K₄`-free graph. -/
theorem IsGoodColouring.mono (hHG : H ≤ G) (hK : IsK4Free G) (h : IsGoodColouring G c) :
    IsGoodColouring H c :=
  ((h.noRainbow hK).mono hHG).isGood

/-- Our `IsK4Free` agrees with Mathlib's `CliqueFree 4`. -/
theorem isK4Free_iff_cliqueFree : IsK4Free G ↔ G.CliqueFree 4 := by
  classical
  constructor
  · intro hK t ht
    obtain ⟨a, s, ha, rfl, hs⟩ := Finset.card_eq_succ.1 ht.card_eq
    obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_three.1 hs
    have hcl := ht.isClique
    have adj : ∀ x ∈ (insert a {b, c, d} : Finset V), ∀ y ∈ (insert a {b, c, d} : Finset V),
        x ≠ y → G.Adj x y := fun x hx y hy hxy => hcl hx hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    refine hK a b c d (adj _ (by simp) _ (by simp) ha.1) (adj _ (by simp) _ (by simp) ha.2.1)
      (adj _ (by simp) _ (by simp) ha.2.2) (adj _ (by simp) _ (by simp) hbc)
      (adj _ (by simp) _ (by simp) hbd) (adj _ (by simp) _ (by simp) hcd)
  · intro hK a b c d hab hac had hbc hbd hcd
    refine hK (insert a {b, c, d}) ((SimpleGraph.is3Clique_triple_iff.2 ⟨hbc, hbd, hcd⟩).insert ?_)
    simp [hab, hac, had]


/-! ### Reduction to "old" vertices

Used for the local operations (Lemmas B, C, D): if every rainbow 4-cycle / every
`K₄` consists of "old" vertices only, it suffices to rule them out among old
vertices. -/

/-- If every 4-cycle with four distinct colours has its first vertex old, then a
rainbow 4-cycle in cyclic colour order consists of old vertices. -/
theorem noRainbow_of_old {old : V → Prop}
    (hnew : ∀ p q r s, G.Adj p q → G.Adj q r → G.Adj r s → G.Adj s p →
      c p ≠ c q → c p ≠ c r → c p ≠ c s → c q ≠ c r → c q ≠ c s → c r ≠ c s → old p)
    (hold : ∀ a b c' d, old a → old b → old c' → old d →
      G.Adj a b → G.Adj b c' → G.Adj c' d → G.Adj d a →
      c a = 0 → c b = 1 → c c' = 2 → c d = 3 → False) :
    NoRainbowCycle G c := by
  intro a b c' d h1 h2 h3 h4 e1 e2 e3 e4
  refine hold a b c' d ?_ ?_ ?_ ?_ h1 h2 h3 h4 e1 e2 e3 e4
  · exact hnew a b c' d h1 h2 h3 h4 (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
      (by simp [*]) (by simp [*])
  · exact hnew b c' d a h2 h3 h4 h1 (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
      (by simp [*]) (by simp [*])
  · exact hnew c' d a b h3 h4 h1 h2 (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
      (by simp [*]) (by simp [*])
  · exact hnew d a b c' h4 h1 h2 h3 (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
      (by simp [*]) (by simp [*])

/-- If the first vertex of every `K₄` is old, and there is no `K₄` on old vertices,
then `G` is `K₄`-free. -/
theorem k4Free_of_old {old : V → Prop}
    (hnew : ∀ a b c d, G.Adj a b → G.Adj a c → G.Adj a d → G.Adj b c → G.Adj b d →
      G.Adj c d → old a)
    (hold : ∀ a b c d, old a → old b → old c → old d →
      G.Adj a b → G.Adj a c → G.Adj a d → G.Adj b c → G.Adj b d → G.Adj c d → False) :
    IsK4Free G := by
  intro a b c d h1 h2 h3 h4 h5 h6
  exact hold a b c d (hnew a b c d h1 h2 h3 h4 h5 h6)
    (hnew b a c d h1.symm h4 h5 h2 h3 h6) (hnew c a b d h2.symm h4.symm h6 h1 h3 h5)
    (hnew d a b c h3.symm h5.symm h6.symm h1 h2 h4) h1 h2 h3 h4 h5 h6


/-! ### Cyclic rainbow pattern

`CycPat k₀ k₁ k₂ k₃` says that the colours of a 4-cycle read `0,1,2,3` cyclically,
in some rotation and direction. It is invariant under the dihedral group, so a
graph has no 4-cycle coloured `0,1,2,3` iff no 4-cycle carries the pattern. -/

/-- The colour sequence `k₀ k₁ k₂ k₃` is `0,1,2,3` up to rotation and reflection. -/
def CycPat (k₀ k₁ k₂ k₃ : Fin 4) : Prop :=
  (k₁ = k₀ + 1 ∧ k₂ = k₀ + 2 ∧ k₃ = k₀ + 3) ∨ (k₁ = k₀ + 3 ∧ k₂ = k₀ + 2 ∧ k₃ = k₀ + 1)

instance (k₀ k₁ k₂ k₃ : Fin 4) : Decidable (CycPat k₀ k₁ k₂ k₃) := by
  unfold CycPat; infer_instance

theorem CycPat.rot {k₀ k₁ k₂ k₃ : Fin 4} : CycPat k₀ k₁ k₂ k₃ → CycPat k₁ k₂ k₃ k₀ := by
  revert k₀ k₁ k₂ k₃; decide

theorem CycPat.refl {k₀ k₁ k₂ k₃ : Fin 4} : CycPat k₀ k₁ k₂ k₃ → CycPat k₀ k₃ k₂ k₁ := by
  revert k₀ k₁ k₂ k₃; decide

theorem CycPat.distinct {k₀ k₁ k₂ k₃ : Fin 4} (h : CycPat k₀ k₁ k₂ k₃) :
    k₀ ≠ k₁ ∧ k₀ ≠ k₂ ∧ k₀ ≠ k₃ ∧ k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ k₂ ≠ k₃ := by
  revert h; revert k₀ k₁ k₂ k₃; decide

private theorem cycPat_cases : ∀ k₀ k₁ k₂ k₃ : Fin 4, CycPat k₀ k₁ k₂ k₃ →
    (k₀ = 0 ∧ k₁ = 1 ∧ k₂ = 2 ∧ k₃ = 3) ∨ (k₁ = 0 ∧ k₂ = 1 ∧ k₃ = 2 ∧ k₀ = 3) ∨
    (k₂ = 0 ∧ k₃ = 1 ∧ k₀ = 2 ∧ k₁ = 3) ∨ (k₃ = 0 ∧ k₀ = 1 ∧ k₁ = 2 ∧ k₂ = 3) ∨
    (k₀ = 0 ∧ k₃ = 1 ∧ k₂ = 2 ∧ k₁ = 3) ∨ (k₃ = 0 ∧ k₂ = 1 ∧ k₁ = 2 ∧ k₀ = 3) ∨
    (k₂ = 0 ∧ k₁ = 1 ∧ k₀ = 2 ∧ k₃ = 3) ∨ (k₁ = 0 ∧ k₀ = 1 ∧ k₃ = 2 ∧ k₂ = 3) := by
  intro k₀ k₁ k₂ k₃ h
  rcases h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;> subst e1 e2 e3 <;> fin_cases k₀ <;> decide

/-- No 4-cycle coloured `0,1,2,3` iff no 4-cycle carries the cyclic rainbow pattern. -/
theorem noRainbow_iff_cycPat :
    NoRainbowCycle G c ↔ ∀ a b c' d, G.Adj a b → G.Adj b c' → G.Adj c' d → G.Adj d a →
      ¬ CycPat (c a) (c b) (c c') (c d) := by
  constructor
  · intro h a b c' d h1 h2 h3 h4 hp
    rcases cycPat_cases _ _ _ _ hp with
      ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ |
      ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
    · exact h a b c' d h1 h2 h3 h4 e1 e2 e3 e4
    · exact h b c' d a h2 h3 h4 h1 e1 e2 e3 e4
    · exact h c' d a b h3 h4 h1 h2 e1 e2 e3 e4
    · exact h d a b c' h4 h1 h2 h3 e1 e2 e3 e4
    · exact h a d c' b h4.symm h3.symm h2.symm h1.symm e1 e2 e3 e4
    · exact h d c' b a h3.symm h2.symm h1.symm h4.symm e1 e2 e3 e4
    · exact h c' b a d h2.symm h1.symm h4.symm h3.symm e1 e2 e3 e4
    · exact h b a d c' h1.symm h4.symm h3.symm h2.symm e1 e2 e3 e4
  · intro h a b c' d h1 h2 h3 h4 e1 e2 e3 e4
    exact h a b c' d h1 h2 h3 h4 (by rw [e1, e2, e3, e4]; decide)

/-- A good colouring gives both chords of every 4-cycle carrying the cyclic rainbow
pattern (in any rotation or direction). -/
theorem IsGoodColouring.chords_of_cycPat (hg : IsGoodColouring G c) {a b c' d : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c') (h3 : G.Adj c' d) (h4 : G.Adj d a)
    (hp : CycPat (c a) (c b) (c c') (c d)) : G.Adj a c' ∧ G.Adj b d := by
  rcases cycPat_cases _ _ _ _ hp with
    ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ |
    ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
  · exact hg a b c' d h1 h2 h3 h4 e1 e2 e3 e4
  · obtain ⟨x, y⟩ := hg b c' d a h2 h3 h4 h1 e1 e2 e3 e4; exact ⟨y.symm, x⟩
  · obtain ⟨x, y⟩ := hg c' d a b h3 h4 h1 h2 e1 e2 e3 e4; exact ⟨x.symm, y.symm⟩
  · obtain ⟨x, y⟩ := hg d a b c' h4 h1 h2 h3 e1 e2 e3 e4; exact ⟨y, x.symm⟩
  · obtain ⟨x, y⟩ := hg a d c' b h4.symm h3.symm h2.symm h1.symm e1 e2 e3 e4
    exact ⟨x, y.symm⟩
  · obtain ⟨x, y⟩ := hg d c' b a h3.symm h2.symm h1.symm h4.symm e1 e2 e3 e4
    exact ⟨y.symm, x.symm⟩
  · obtain ⟨x, y⟩ := hg c' b a d h2.symm h1.symm h4.symm h3.symm e1 e2 e3 e4
    exact ⟨x.symm, y⟩
  · obtain ⟨x, y⟩ := hg b a d c' h1.symm h4.symm h3.symm h2.symm e1 e2 e3 e4
    exact ⟨y, x⟩

/-- Pattern version of `noRainbow_of_old`: it suffices that a patterned 4-cycle
cannot start at a non-old vertex, and that there is no patterned 4-cycle on old
vertices. -/
theorem noRainbow_of_old_pat {old : V → Prop}
    (hnew : ∀ p q r s, G.Adj p q → G.Adj q r → G.Adj r s → G.Adj s p →
      CycPat (c p) (c q) (c r) (c s) → old p)
    (hold : ∀ a b c' d, old a → old b → old c' → old d →
      G.Adj a b → G.Adj b c' → G.Adj c' d → G.Adj d a →
      CycPat (c a) (c b) (c c') (c d) → False) :
    NoRainbowCycle G c := by
  rw [noRainbow_iff_cycPat]
  intro a b c' d h1 h2 h3 h4 hp
  exact hold a b c' d (hnew a b c' d h1 h2 h3 h4 hp) (hnew b c' d a h2 h3 h4 h1 hp.rot)
    (hnew c' d a b h3 h4 h1 h2 hp.rot.rot) (hnew d a b c' h4 h1 h2 h3 hp.rot.rot.rot)
    h1 h2 h3 h4 hp

end WRPlanar
