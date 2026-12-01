import Defs

/-!
# Lemma A: the colour-order criterion

Let `c : V → Fin 4` be a proper colouring of `G` that is *good*: every 4-cycle
`a b c' d` coloured `0, 1, 2, 3` in cyclic order has both chords (so spans a
`K₄`). Then orienting `u → v` whenever `c u < c v` is semi-transitive.
-/

namespace WRPlanar

variable {V : Type*} (G : SimpleGraph V)

/-- A proper colouring. -/
def IsProperColouring (c : V → Fin 4) : Prop :=
  ∀ {u v}, G.Adj u v → c u ≠ c v

/-- A colouring is *good* if every 4-cycle coloured `0,1,2,3` in cyclic order
has both chords. -/
def IsGoodColouring (c : V → Fin 4) : Prop :=
  ∀ a b c' d, G.Adj a b → G.Adj b c' → G.Adj c' d → G.Adj d a →
    c a = 0 → c b = 1 → c c' = 2 → c d = 3 → G.Adj a c' ∧ G.Adj b d

/-- The colour-order orientation. -/
def colourOrder (c : V → Fin 4) (u v : V) : Prop :=
  G.Adj u v ∧ c u < c v

variable {G}

theorem colourOrder_isOrientation {c : V → Fin 4} (hc : IsProperColouring G c) :
    IsOrientation G (colourOrder G c) where
  adj h := h.1
  total {u v} h := by
    rcases lt_or_gt_of_ne (hc h) with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h.symm, h'⟩
  asymm h h' := lt_asymm h.2 h'.2

theorem colourOrder_transGen {c : V → Fin 4} {u v : V}
    (h : Relation.TransGen (colourOrder G c) u v) : c u < c v := by
  induction h with
  | single h => exact h.2
  | tail _ h ih => exact ih.trans h.2

theorem colourOrder_isAcyclic (c : V → Fin 4) : IsAcyclic (colourOrder G c) :=
  fun _ h => lt_irrefl _ (colourOrder_transGen h)

theorem colourOrder_isShortcutFree {c : V → Fin 4} (hg : IsGoodColouring G c) :
    IsShortcutFree (colourOrder G c) := by
  intro p hp hlen hch hend
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c', _ | ⟨d, rest⟩⟩⟩⟩ <;> simp at hlen
  case cons.cons.cons.cons =>
    simp only [List.isChain_cons_cons] at hch
    obtain ⟨⟨hab, cab⟩, ⟨hbc, cbc⟩, ⟨hcd, ccd⟩, hrest⟩ := hch
    cases rest with
    | cons e rest =>
      exfalso
      simp only [List.isChain_cons_cons] at hrest
      have := hrest.1.2
      have h1 := cab.trans (cbc.trans (ccd.trans this))
      have : (c e : ℕ) < 4 := (c e).isLt
      simp only [Fin.lt_def] at cab cbc ccd this
      omega
    | nil =>
      simp only [List.head_cons, List.getLast_cons, ne_eq, reduceCtorEq, not_false_eq_true,
        List.getLast_singleton] at hend
      obtain ⟨had, cad⟩ := hend
      have h0 : c a = 0 := by
        ext; have := (c d).isLt; simp only [Fin.lt_def] at cab cbc ccd; simp; omega
      have h1 : c b = 1 := by
        ext; have := (c d).isLt; simp only [Fin.lt_def] at cab cbc ccd; simp; omega
      have h2 : c c' = 2 := by
        ext; have := (c d).isLt; simp only [Fin.lt_def] at cab cbc ccd; simp; omega
      have h3 : c d = 3 := by
        ext; have := (c d).isLt; simp only [Fin.lt_def] at cab cbc ccd; simp; omega
      obtain ⟨hac, hbd⟩ := hg a b c' d hab hbc hcd had.symm h0 h1 h2 h3
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
      have mk : ∀ {x y}, G.Adj x y → c x < c y → colourOrder G c x y := fun h h' => ⟨h, h'⟩
      exact ⟨⟨mk hab cab, mk hac (cab.trans cbc), mk had cad⟩,
        ⟨mk hbc cbc, mk hbd (cbc.trans ccd)⟩, mk hcd ccd, fun _ h => h.elim⟩

/-- **Lemma A (colour-order criterion).** A good proper 4-colouring yields a
semi-transitive orientation (hence `G` is word-representable). -/
theorem colourOrder_semiTransitive {c : V → Fin 4} (hc : IsProperColouring G c)
    (hg : IsGoodColouring G c) :
    IsOrientation G (colourOrder G c) ∧ IsSemiTransitive (colourOrder G c) :=
  ⟨colourOrder_isOrientation hc, colourOrder_isAcyclic c, colourOrder_isShortcutFree hg⟩

theorem isSemiTransitivelyOrientable_of_goodColouring {c : V → Fin 4}
    (hc : IsProperColouring G c) (hg : IsGoodColouring G c) :
    IsSemiTransitivelyOrientable G :=
  ⟨_, colourOrder_semiTransitive hc hg⟩

end WRPlanar
