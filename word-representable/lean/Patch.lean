import GoodBasics

/-!
# Lemma D: replacing a vertex by a patch (abstract form)

Let `G` be `K₄`-free with a proper good colouring `c`, and let `v` be a vertex
adjacent to `x`, `y`, `z`. A *patch* is abstracted as `PatchData`:

* a type `W` of interior vertices with a graph `pa` on them;
* an attachment relation `att a w` joining old vertices `a ∈ {x,y,z}` to interior `w`;
* a side function `side : W → Bool` such that `pa` is bipartite with respect to
  `side` and every attached interior vertex lies on side `true` ("side B").

Geometrically, `x,y,z` and the side-`false` interior vertices form side A of the
bipartite patch; side-`true` vertices form side B. This is exactly what the
paper's proof uses: a patch is a disk all of whose inner faces are 4-faces, so it is
bipartite, and `x, y, z` lie on one side of the hexagon `x z′ y x′ z y′`;
interior vertices of the disk are adjacent only to vertices of the patch.

The new graph `patchGraph` on `V ⊕ W` deletes all edges at `v` (so `inl v` is an
isolated vertex — the actual patched graph is the induced subgraph on the other
vertices, and an isolated vertex changes none of the properties below) and adds
the patch. Colouring: side B ↦ `c v`, side-A interior ↦ `α ≠ c v`.

Neither the degree of `v` nor planarity is needed for the conclusion.
-/

set_option linter.flexible false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

namespace WRPlanar

variable {V W : Type*}

/-- Abstract patch data for replacing `v` (with neighbours `x y z`). -/
structure PatchData (x y z : V) (W : Type*) where
  pa : SimpleGraph W
  att : V → W → Prop
  side : W → Bool
  att_mem : ∀ {a w}, att a w → a = x ∨ a = y ∨ a = z
  att_side : ∀ {a w}, att a w → side w = true
  bip : ∀ {w w'}, pa.Adj w w' → side w ≠ side w'

variable {G : SimpleGraph V} {v x y z : V}

/-- Adjacency of the patched graph. -/
def patchAdj (G : SimpleGraph V) (v : V) (P : PatchData x y z W) : V ⊕ W → V ⊕ W → Prop
  | .inl a, .inl b => G.Adj a b ∧ a ≠ v ∧ b ≠ v
  | .inl a, .inr w => P.att a w
  | .inr w, .inl a => P.att a w
  | .inr w, .inr w' => P.pa.Adj w w'

/-- `G` with all edges at `v` removed and the patch `P` glued in at `x, y, z`. -/
def patchGraph (G : SimpleGraph V) (v : V) (P : PatchData x y z W) : SimpleGraph (V ⊕ W) where
  Adj := patchAdj G v P
  symm := ⟨by
    rintro (a|w) (b|w') h <;> simp only [patchAdj] at h ⊢
    · exact ⟨h.1.symm, h.2.2, h.2.1⟩
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (a|w) h <;> simp only [patchAdj] at h
    · exact h.1.ne rfl
    · exact h.ne rfl⟩

/-- The colouring of Lemma D. -/
def patchColour (c : V → Fin 4) (v : V) (α : Fin 4) (P : PatchData x y z W) : V ⊕ W → Fin 4
  | .inl a => c a
  | .inr w => if P.side w then c v else α

variable {P : PatchData x y z W} {c : V → Fin 4} {α : Fin 4}

@[simp] theorem patchGraph_inl_inl {a b : V} :
    (patchGraph G v P).Adj (.inl a) (.inl b) ↔ G.Adj a b ∧ a ≠ v ∧ b ≠ v := Iff.rfl
@[simp] theorem patchGraph_inl_inr {a : V} {w : W} :
    (patchGraph G v P).Adj (.inl a) (.inr w) ↔ P.att a w := Iff.rfl
@[simp] theorem patchGraph_inr_inl {a : V} {w : W} :
    (patchGraph G v P).Adj (.inr w) (.inl a) ↔ P.att a w := Iff.rfl
@[simp] theorem patchGraph_inr_inr {w w' : W} :
    (patchGraph G v P).Adj (.inr w) (.inr w') ↔ P.pa.Adj w w' := Iff.rfl

@[simp] theorem patchColour_inl {a : V} : patchColour c v α P (.inl a) = c a := rfl

theorem patchColour_B {w : W} (h : P.side w = true) : patchColour c v α P (.inr w) = c v := by
  simp [patchColour, h]

theorem patchColour_A {w : W} (h : P.side w = false) : patchColour c v α P (.inr w) = α := by
  simp [patchColour, h]

section
variable (hx : G.Adj v x) (hy : G.Adj v y) (hz : G.Adj v z)
include hx hy hz

theorem att_adj {a : V} {w : W} (h : P.att a w) : G.Adj v a := by
  rcases P.att_mem h with rfl | rfl | rfl <;> assumption

omit hx hy hz in
/-- Every neighbour of a side-A interior vertex is a side-B interior vertex. -/
theorem patch_nbr_sideA {w : W} (hw : P.side w = false) {q : V ⊕ W}
    (h : (patchGraph G v P).Adj (.inr w) q) : ∃ w', q = .inr w' ∧ P.side w' = true := by
  rcases q with a | w'
  · have := P.att_side (show P.att a w from h); simp_all
  · refine ⟨w', rfl, ?_⟩
    have := P.bip (show P.pa.Adj w w' from h); simp_all

omit hx hy hz in
theorem patchColour_nbr_sideA {w : W} (hw : P.side w = false) {q : V ⊕ W}
    (h : (patchGraph G v P).Adj (.inr w) q) : patchColour c v α P q = c v := by
  obtain ⟨w', rfl, h'⟩ := patch_nbr_sideA hw h
  exact patchColour_B h'

omit hx hy hz in
/-- A neighbour of a side-B interior vertex is an attachment vertex or side-A. -/
theorem patch_nbr_sideB {w : W} (hw : P.side w = true) {q : V ⊕ W}
    (h : (patchGraph G v P).Adj (.inr w) q) :
    (∃ a, q = .inl a ∧ P.att a w) ∨ (∃ w', q = .inr w' ∧ P.side w' = false) := by
  rcases q with a | w'
  · exact Or.inl ⟨a, rfl, h⟩
  · refine Or.inr ⟨w', rfl, ?_⟩
    have := P.bip (show P.pa.Adj w w' from h); simp_all

theorem patch_proper (hc : IsProperColouring G c) (hα : α ≠ c v) :
    IsProperColouring (patchGraph G v P) (patchColour c v α P) := by
  rintro (a|w) (b|w') h
  · exact hc h.1
  · have h' : P.att a w' := h
    rw [patchColour_inl, patchColour_B (P.att_side h')]
    exact (hc (att_adj hx hy hz h')).symm
  · have h' : P.att b w := h
    rw [patchColour_inl, patchColour_B (P.att_side h')]
    exact hc (att_adj hx hy hz h')
  · have h' : P.pa.Adj w w' := h
    have hb := P.bip h'
    cases hs : P.side w <;> cases hs' : P.side w'
    · exact absurd (hs.trans hs'.symm) hb
    · rw [patchColour_A hs, patchColour_B hs']; exact hα
    · rw [patchColour_B hs, patchColour_A hs']; exact hα.symm
    · exact absurd (hs.trans hs'.symm) hb

theorem patch_K4Free (hK : IsK4Free G) : IsK4Free (patchGraph G v P) := by
  refine k4Free_of_old (old := fun p => ∃ a, p = .inl a) ?_ ?_
  · rintro (a|w) b c d h1 h2 h3 h4 h5 h6
    · exact ⟨a, rfl⟩
    exfalso
    cases hw : P.side w
    · obtain ⟨wb, rfl, hb⟩ := patch_nbr_sideA hw h1
      obtain ⟨wc, rfl, hc⟩ := patch_nbr_sideA hw h2
      exact P.bip (show P.pa.Adj wb wc from h4) (hb.trans hc.symm)
    · -- every neighbour is an attachment vertex, else a side-A vertex adjacent to two
      -- mutually adjacent side-B vertices
      have key : ∀ q r, (patchGraph G v P).Adj (.inr w) q → (patchGraph G v P).Adj (.inr w) r →
          (patchGraph G v P).Adj q r → ∃ a, q = .inl a ∧ P.att a w := by
        intro q r hq hr hqr
        rcases patch_nbr_sideB hw hq with h | ⟨wq, rfl, hwq⟩
        · exact h
        · exfalso
          obtain ⟨wr, rfl, hwr⟩ := patch_nbr_sideA hwq hqr
          exact P.bip (show P.pa.Adj w wr from hr) (hw.trans hwr.symm)
      obtain ⟨b, rfl, hb⟩ := key b c h1 h2 h4
      obtain ⟨c, rfl, hc⟩ := key c d h2 h3 h6
      obtain ⟨d, rfl, hd⟩ := key d (.inl b) h3 h1 h5.symm
      exact hK v b c d (att_adj hx hy hz hb) (att_adj hx hy hz hc) (att_adj hx hy hz hd)
        h4.1 h5.1 h6.1
  · rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ ⟨d, rfl⟩ h1 h2 h3 h4 h5 h6
    exact hK a b c d h1.1 h2.1 h3.1 h4.1 h5.1 h6.1

theorem patch_noRainbow (hK : IsK4Free G) (hg : IsGoodColouring G c) :
    NoRainbowCycle (patchGraph G v P) (patchColour c v α P) := by
  have hG := (noRainbow_iff_cycPat (G := G)).1 (hg.noRainbow hK)
  refine noRainbow_of_old_pat (old := fun p => ∃ a, p = .inl a) ?_ ?_
  · rintro (a|w) q r s h1 h2 h3 h4 hp
    · exact ⟨a, rfl⟩
    exfalso
    have hd := hp.distinct
    cases hw : P.side w
    · exact hd.2.2.2.2.1 ((patchColour_nbr_sideA hw h1).trans
        (patchColour_nbr_sideA hw h4.symm).symm)
    · have hpc : patchColour c v α P (.inr w) = c v := patchColour_B hw
      -- the two cycle-neighbours of `inr w` are attachment vertices
      have nb : ∀ q r, (patchGraph G v P).Adj (.inr w) q → (patchGraph G v P).Adj q r →
          patchColour c v α P (.inr w) ≠ patchColour c v α P r → ∃ a, q = .inl a ∧ P.att a w := by
        intro q r hq hqr hne
        rcases patch_nbr_sideB hw hq with h | ⟨wq, rfl, hwq⟩
        · exact h
        · exact (hne (hpc.trans (patchColour_nbr_sideA hwq hqr).symm)).elim
      obtain ⟨a, rfl, ha⟩ := nb q r h1 h2 hd.2.1
      obtain ⟨b, rfl, hb⟩ := nb s r h4.symm h3.symm hd.2.1
      rcases r with u | wr
      · have hau : G.Adj a u := h2.1
        have hub : G.Adj u b := h3.1
        refine hG v a u b (att_adj hx hy hz ha) hau hub (att_adj hx hy hz hb).symm ?_
        simpa [hpc] using hp
      · cases hwr : P.side wr
        · exact hd.2.2.2.2.1 ((patchColour_nbr_sideA hwr h2.symm).trans
            (patchColour_nbr_sideA hwr h3).symm)
        · exact hd.2.1 (hpc.trans (patchColour_B hwr).symm)
  · rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c', rfl⟩ ⟨d, rfl⟩ h1 h2 h3 h4 hp
    exact hG a b c' d h1.1 h2.1 h3.1 h4.1 hp

/-- **Lemma D (patches, abstract form).** If `G` is `K₄`-free with a proper good
colouring `c`, and `v` is adjacent to `x, y, z`, then replacing `v` by any patch
(`PatchData`) gives a `K₄`-free graph, and colouring side B with `c v` and the other
interior vertices with `α ≠ c v` is proper and good. -/
theorem patch_lemmaD (hK : IsK4Free G) (hc : IsProperColouring G c) (hg : IsGoodColouring G c)
    (hα : α ≠ c v) :
    IsK4Free (patchGraph G v P) ∧ IsProperColouring (patchGraph G v P) (patchColour c v α P) ∧
      IsGoodColouring (patchGraph G v P) (patchColour c v α P) :=
  ⟨patch_K4Free hx hy hz hK, patch_proper hx hy hz hc hα,
    (patch_noRainbow hx hy hz hK hg).isGood⟩

end

/-! ### Lemma D′: the free tip

If all patch-neighbours of a side-B vertex `t` (a tip) have colour `α` — its attachment
vertices are coloured `α` by hypothesis, and its interior neighbours are side-A vertices,
coloured `α` by the patch colouring — then `t` may be recoloured with any `γ ≠ α`. -/

variable [DecidableEq V] [DecidableEq W]

/-- The Lemma D colouring with the tip `t` recoloured `γ`. -/
def patchColourTip (c : V → Fin 4) (v : V) (α : Fin 4) (P : PatchData x y z W) (t : W)
    (γ : Fin 4) : V ⊕ W → Fin 4 :=
  Function.update (patchColour c v α P) (.inr t) γ

section
variable (hx : G.Adj v x) (hy : G.Adj v y) (hz : G.Adj v z)
include hx hy hz

omit hx hy hz [DecidableEq V] [DecidableEq W] in
/-- Every neighbour of the tip `t` has colour `α` under the Lemma D colouring. -/
theorem patchColour_nbr_tip {t : W} (ht : P.side t = true)
    (hatt : ∀ a, P.att a t → c a = α) {q : V ⊕ W} (h : (patchGraph G v P).Adj (.inr t) q) :
    patchColour c v α P q = α := by
  rcases patch_nbr_sideB ht h with ⟨a, rfl, ha⟩ | ⟨w', rfl, hw'⟩
  · exact hatt a ha
  · exact patchColour_A hw'

/-- **Lemma D′ (free tip).** In the setting of Lemma D, let `t` be a side-B vertex all of
whose attachment vertices have colour `α` (in the application: `t` is the tip between the
face-neighbours `u₁, u₂` of `v`, and `α := c u₁ = c u₂`). Then recolouring `t` with any
`γ ≠ α` keeps the Lemma D colouring proper and good: every 4-cycle through `t` repeats `α`. -/
theorem patch_lemmaD' (hK : IsK4Free G) (hc : IsProperColouring G c) (hg : IsGoodColouring G c)
    (hα : α ≠ c v) {t : W} (ht : P.side t = true) (hatt : ∀ a, P.att a t → c a = α)
    {γ : Fin 4} (hγ : γ ≠ α) :
    IsProperColouring (patchGraph G v P) (patchColourTip c v α P t γ) ∧
      IsGoodColouring (patchGraph G v P) (patchColourTip c v α P t γ) := by
  have hprop : IsProperColouring (patchGraph G v P) (patchColour c v α P) :=
    patch_proper (P := P) hx hy hz hc hα
  have hnr := (noRainbow_iff_cycPat (G := patchGraph G v P)).1
    (patch_noRainbow (P := P) (α := α) hx hy hz hK hg)
  -- neighbours of `t` keep their colour `α`
  have nbr : ∀ q, (patchGraph G v P).Adj (.inr t) q → patchColourTip c v α P t γ q = α := by
    intro q hq
    have hne : q ≠ .inr t := fun e => (patchGraph G v P).loopless.irrefl _ (e ▸ hq)
    rw [patchColourTip, Function.update_of_ne hne]
    exact patchColour_nbr_tip ht hatt hq
  have off : ∀ q, q ≠ .inr t → patchColourTip c v α P t γ q = patchColour c v α P q :=
    fun q hq => Function.update_of_ne hq _ _
  have at_t : patchColourTip c v α P t γ (.inr t) = γ := Function.update_self _ _ _
  refine ⟨?_, NoRainbowCycle.isGood ?_⟩
  · intro u w huw
    by_cases hu : u = .inr t
    · subst hu; rw [at_t, nbr w huw]; exact hγ
    by_cases hw : w = .inr t
    · subst hw; rw [at_t, nbr u huw.symm]; exact hγ.symm
    rw [off u hu, off w hw]; exact hprop huw
  · refine noRainbow_of_old_pat (old := fun q => q ≠ .inr t) ?_ ?_
    · rintro p q r s h1 _ _ h4 hp rfl
      exact hp.distinct.2.2.2.2.1 ((nbr q h1).trans (nbr s h4.symm).symm)
    · intro a b c' d ha hb hc' hd h1 h2 h3 h4 hp
      rw [off a ha, off b hb, off c' hc', off d hd] at hp
      exact hnr a b c' d h1 h2 h3 h4 hp

end

end WRPlanar
