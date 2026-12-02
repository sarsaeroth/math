import GoodBasics

/-!
# Lemma B: Ore composition with `K₄` (diamond expansion)

Let `G` be `K₄`-free with a good colouring `c`, and `xy` an edge. The graph
`oreK4 G x y` on `V ⊕ Fin 3` deletes `xy`, adds a triangle `a b z`
(`a = inr 0`, `b = inr 1`, `z = inr 2`) and the edges `xa`, `xb`, `yz`.
Colour `z` with `c x` and `a`, `b` with distinct colours `α, β ≠ c x`.
Then the new colouring is proper and good, and the new graph is `K₄`-free.
-/

set_option linter.flexible false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

namespace WRPlanar

variable {V : Type*}

/-- Adjacency of the Ore composition of `G` (at the edge `xy`) with `K₄`. -/
def oreAdj (G : SimpleGraph V) (x y : V) : V ⊕ Fin 3 → V ⊕ Fin 3 → Prop
  | .inl u, .inl v => G.Adj u v ∧ ¬ (u = x ∧ v = y) ∧ ¬ (u = y ∧ v = x)
  | .inl u, .inr i => (u = x ∧ i ≠ 2) ∨ (u = y ∧ i = 2)
  | .inr i, .inl u => (u = x ∧ i ≠ 2) ∨ (u = y ∧ i = 2)
  | .inr i, .inr j => i ≠ j

/-- `G − xy + triangle abz + xa + xb + yz`. -/
def oreK4 (G : SimpleGraph V) (x y : V) : SimpleGraph (V ⊕ Fin 3) where
  Adj := oreAdj G x y
  symm := ⟨by
    rintro (u|i) (v|j) h <;> simp only [oreAdj] at h ⊢
    · exact ⟨h.1.symm, fun h' => h.2.2 ⟨h'.2, h'.1⟩, fun h' => h.2.1 ⟨h'.2, h'.1⟩⟩
    · exact h
    · exact h
    · exact Ne.symm h⟩
  loopless := ⟨by
    rintro (u|i) h <;> simp only [oreAdj] at h
    · exact h.1.ne rfl
    · exact h rfl⟩

/-- The colouring of Lemma B: old vertices keep `c`, `a ↦ α`, `b ↦ β`, `z ↦ c x`. -/
def oreColour (c : V → Fin 4) (x : V) (α β : Fin 4) : V ⊕ Fin 3 → Fin 4
  | .inl u => c u
  | .inr i => ![α, β, c x] i

variable {G : SimpleGraph V} {x y : V} {c : V → Fin 4} {α β : Fin 4}

@[simp] theorem oreK4_adj_inl_inl {u v : V} :
    (oreK4 G x y).Adj (.inl u) (.inl v) ↔ G.Adj u v ∧ ¬ (u = x ∧ v = y) ∧ ¬ (u = y ∧ v = x) :=
  Iff.rfl
@[simp] theorem oreK4_adj_inl_inr {u : V} {i : Fin 3} :
    (oreK4 G x y).Adj (.inl u) (.inr i) ↔ (u = x ∧ i ≠ 2) ∨ (u = y ∧ i = 2) := Iff.rfl
@[simp] theorem oreK4_adj_inr_inl {u : V} {i : Fin 3} :
    (oreK4 G x y).Adj (.inr i) (.inl u) ↔ (u = x ∧ i ≠ 2) ∨ (u = y ∧ i = 2) := Iff.rfl
@[simp] theorem oreK4_adj_inr_inr {i j : Fin 3} :
    (oreK4 G x y).Adj (.inr i) (.inr j) ↔ i ≠ j := Iff.rfl

@[simp] theorem oreColour_inl {u : V} : oreColour c x α β (.inl u) = c u := rfl
@[simp] theorem oreColour_a : oreColour c x α β (.inr 0) = α := rfl
@[simp] theorem oreColour_b : oreColour c x α β (.inr 1) = β := rfl
@[simp] theorem oreColour_z : oreColour c x α β (.inr 2) = c x := rfl

theorem oreK4_proper (hc : IsProperColouring G c) (hxy : G.Adj x y)
    (hα : α ≠ c x) (hβ : β ≠ c x) (hαβ : α ≠ β) :
    IsProperColouring (oreK4 G x y) (oreColour c x α β) := by
  have hcxy := hc hxy
  rintro (u|i) (v|j) h
  · exact hc h.1
  · fin_cases j <;> simp at h ⊢ <;> rcases h with rfl | rfl <;> simp_all [eq_comm]
  · fin_cases i <;> simp at h ⊢ <;> rcases h with rfl | rfl <;> simp_all [eq_comm]
  · fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- A 4-cycle of the new graph with four distinct colours avoids the new vertices. -/
theorem oreK4_cycle_old (hxy : G.Adj x y) (hα : α ≠ c x) (hβ : β ≠ c x) (hαβ : α ≠ β)
    (p q r s : V ⊕ Fin 3) (h1 : (oreK4 G x y).Adj p q) (h2 : (oreK4 G x y).Adj q r)
    (h3 : (oreK4 G x y).Adj r s) (h4 : (oreK4 G x y).Adj s p)
    (d1 : oreColour c x α β p ≠ oreColour c x α β q)
    (d2 : oreColour c x α β p ≠ oreColour c x α β r)
    (d3 : oreColour c x α β p ≠ oreColour c x α β s)
    (d4 : oreColour c x α β q ≠ oreColour c x α β r)
    (d5 : oreColour c x α β q ≠ oreColour c x α β s)
    (d6 : oreColour c x α β r ≠ oreColour c x α β s) : ∃ u, p = .inl u := by
  have hne : x ≠ y := hxy.ne
  rcases p with u | i
  · exact ⟨u, rfl⟩
  exfalso
  fin_cases i <;> rcases q with u | j <;> rcases s with t | l <;>
    (try fin_cases j) <;> (try fin_cases l) <;> simp at h1 h4 <;>
    (try obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := h1) <;> (try obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := h4) <;>
    (try subst_vars) <;> rcases r with w | k <;> (try fin_cases k) <;>
    simp_all

theorem oreK4_K4_old (hxy : G.Adj x y) (a b c' d : V ⊕ Fin 3)
    (h1 : (oreK4 G x y).Adj a b) (h2 : (oreK4 G x y).Adj a c') (h3 : (oreK4 G x y).Adj a d)
    (h4 : (oreK4 G x y).Adj b c') (h5 : (oreK4 G x y).Adj b d)
    (h6 : (oreK4 G x y).Adj c' d) : ∃ u, a = .inl u := by
  have hne : x ≠ y := hxy.ne
  rcases a with u | i
  · exact ⟨u, rfl⟩
  exfalso
  fin_cases i <;> rcases b with u | j <;> rcases c' with t | l <;> rcases d with w | k <;>
    (try fin_cases j) <;> (try fin_cases l) <;> (try fin_cases k) <;> simp at h1 h2 h3 <;>
    (try obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := h1) <;> (try obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := h2) <;>
    (try obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := h3) <;> simp_all

/-- **Lemma B (Ore composition with `K₄`).** If `G` is `K₄`-free with a proper good
colouring `c` and `xy ∈ E(G)`, then `G − xy + abz + xa + xb + yz` is `K₄`-free and
the colouring `z ↦ c x`, `a ↦ α`, `b ↦ β` (`α ≠ β`, both `≠ c x`) is proper and good. -/
theorem oreK4_lemmaB (hK : IsK4Free G) (hc : IsProperColouring G c) (hg : IsGoodColouring G c)
    (hxy : G.Adj x y) (hα : α ≠ c x) (hβ : β ≠ c x) (hαβ : α ≠ β) :
    IsK4Free (oreK4 G x y) ∧ IsProperColouring (oreK4 G x y) (oreColour c x α β) ∧
      IsGoodColouring (oreK4 G x y) (oreColour c x α β) := by
  refine ⟨?_, oreK4_proper hc hxy hα hβ hαβ, ?_⟩
  · refine k4Free_of_old (old := fun p => ∃ u, p = .inl u)
      (fun a b c d h1 h2 h3 h4 h5 h6 => oreK4_K4_old hxy a b c d h1 h2 h3 h4 h5 h6) ?_
    rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ ⟨d, rfl⟩ h1 h2 h3 h4 h5 h6
    exact hK a b c d h1.1 h2.1 h3.1 h4.1 h5.1 h6.1
  · refine NoRainbowCycle.isGood (noRainbow_of_old (old := fun p => ∃ u, p = .inl u)
      (fun p q r s h1 h2 h3 h4 d1 d2 d3 d4 d5 d6 =>
        oreK4_cycle_old hxy hα hβ hαβ p q r s h1 h2 h3 h4 d1 d2 d3 d4 d5 d6) ?_)
    rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c', rfl⟩ ⟨d, rfl⟩ h1 h2 h3 h4 e1 e2 e3 e4
    exact hg.noRainbow hK a b c' d h1.1 h2.1 h3.1 h4.1 e1 e2 e3 e4

end WRPlanar
