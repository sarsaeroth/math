import GoodBasics

/-!
# Lemma C: Havel's quasi-edge `H₀`

`H₀` has vertices `a b c d e f` (here `inr 0, …, inr 5`) and terminals `q r`, with
edges `ab ac bc ad de df ef qe qb rf rc`. The graph `quasiEdge G q r` on
`V ⊕ Fin 6` removes the pair `qr` from `G` (if it was an edge) and glues in `H₀`.

* `quasiEdge_cycle_old`: every 4-cycle (four distinct vertices) of the new graph
  consists of old vertices — `H₀` creates no new 4-cycle.
* `quasiEdge_lemmaC`: if `G − qr` is `K₄`-free and `c` is good on `G − qr`, then
  the new graph is `K₄`-free and **every** proper colouring extending `c` is good.
* `h0Colour_proper`: the explicit colouring `a=R, b=σ, c=Q, d=Q, e=R, f=φ`
  (`Q = c q`, `R = c r`, `σ, φ ∉ {Q, R}`) is proper.
-/

set_option linter.flexible false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

namespace WRPlanar

variable {V : Type*}

/-- Edges of `H₀` among its six inner vertices `a b c d e f = 0 … 5`. -/
def h0Edges : List (Fin 6 × Fin 6) := [(0, 1), (0, 2), (1, 2), (0, 3), (3, 4), (3, 5), (4, 5)]

/-- Adjacency inside `H₀`. -/
def h0Adj (i j : Fin 6) : Prop := (i, j) ∈ h0Edges ∨ (j, i) ∈ h0Edges

instance : DecidableRel h0Adj := fun i j =>
  inferInstanceAs (Decidable ((i, j) ∈ h0Edges ∨ (j, i) ∈ h0Edges))

/-- Attachment of the terminals: `q ∼ b, e` and `r ∼ c, f`. -/
def h0Att (q r u : V) (i : Fin 6) : Prop := (u = q ∧ (i = 1 ∨ i = 4)) ∨ (u = r ∧ (i = 2 ∨ i = 5))

/-- Adjacency of `G` with the pair `qr` replaced by `H₀`. -/
def quasiAdj (G : SimpleGraph V) (q r : V) : V ⊕ Fin 6 → V ⊕ Fin 6 → Prop
  | .inl u, .inl v => G.Adj u v ∧ ¬ (u = q ∧ v = r) ∧ ¬ (u = r ∧ v = q)
  | .inl u, .inr i => h0Att q r u i
  | .inr i, .inl u => h0Att q r u i
  | .inr i, .inr j => h0Adj i j

theorem h0Adj_symm {i j : Fin 6} (h : h0Adj i j) : h0Adj j i := h.symm
theorem h0Adj_irrefl (i : Fin 6) : ¬ h0Adj i i := by revert i; decide

/-- `G` with the pair `qr` replaced by Havel's quasi-edge `H₀`. -/
def quasiEdge (G : SimpleGraph V) (q r : V) : SimpleGraph (V ⊕ Fin 6) where
  Adj := quasiAdj G q r
  symm := ⟨by
    rintro (u|i) (v|j) h <;> simp only [quasiAdj] at h ⊢
    · exact ⟨h.1.symm, fun h' => h.2.2 ⟨h'.2, h'.1⟩, fun h' => h.2.1 ⟨h'.2, h'.1⟩⟩
    · exact h
    · exact h
    · exact h0Adj_symm h⟩
  loopless := ⟨by
    rintro (u|i) h <;> simp only [quasiAdj] at h
    · exact h.1.ne rfl
    · exact h0Adj_irrefl i h⟩

/-- `G − qr` (the old part of `quasiEdge G q r`). -/
def delPair (G : SimpleGraph V) (q r : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ (u = q ∧ v = r) ∧ ¬ (u = r ∧ v = q)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2.2 ⟨h'.2, h'.1⟩, fun h' => h.2.1 ⟨h'.2, h'.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem delPair_le (G : SimpleGraph V) (q r : V) : delPair G q r ≤ G := fun _ _ h => h.1

variable {G : SimpleGraph V} {q r : V}

@[simp] theorem quasiEdge_inl_inl {u v : V} :
    (quasiEdge G q r).Adj (.inl u) (.inl v) ↔ (delPair G q r).Adj u v := Iff.rfl
@[simp] theorem quasiEdge_inl_inr {u : V} {i : Fin 6} :
    (quasiEdge G q r).Adj (.inl u) (.inr i) ↔
      (u = q ∧ (i = 1 ∨ i = 4)) ∨ (u = r ∧ (i = 2 ∨ i = 5)) := Iff.rfl
@[simp] theorem quasiEdge_inr_inl {u : V} {i : Fin 6} :
    (quasiEdge G q r).Adj (.inr i) (.inl u) ↔
      (u = q ∧ (i = 1 ∨ i = 4)) ∨ (u = r ∧ (i = 2 ∨ i = 5)) := Iff.rfl
@[simp] theorem quasiEdge_inr_inr {i j : Fin 6} :
    (quasiEdge G q r).Adj (.inr i) (.inr j) ↔ h0Adj i j := Iff.rfl
@[simp] theorem delPair_adj {u v : V} :
    (delPair G q r).Adj u v ↔ G.Adj u v ∧ ¬ (u = q ∧ v = r) ∧ ¬ (u = r ∧ v = q) := Iff.rfl

/-- `H₀` creates no new 4-cycle: a 4-cycle on distinct vertices starts at an old vertex. -/
theorem quasiEdge_cycle_old (hqr : q ≠ r) (p p2 p3 p4 : V ⊕ Fin 6)
    (h1 : (quasiEdge G q r).Adj p p2) (h2 : (quasiEdge G q r).Adj p2 p3)
    (h3 : (quasiEdge G q r).Adj p3 p4) (h4 : (quasiEdge G q r).Adj p4 p)
    (d2 : p ≠ p3) (d5 : p2 ≠ p4) : ∃ u, p = .inl u := by
  rcases p with u | i
  · exact ⟨u, rfl⟩
  exfalso
  fin_cases i <;> rcases p2 with u | j <;> rcases p4 with t | l <;>
    (try fin_cases j) <;> (try fin_cases l) <;>
    simp [h0Adj, h0Edges] at h1 h4 <;>
    (try obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := h1) <;> (try obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := h4) <;>
    (try subst_vars) <;> rcases p3 with w | k <;> (try fin_cases k) <;>
    simp_all [h0Adj, h0Edges]

theorem quasiEdge_K4_old (hqr : q ≠ r) (a b c' d : V ⊕ Fin 6)
    (h1 : (quasiEdge G q r).Adj a b) (h2 : (quasiEdge G q r).Adj a c')
    (h3 : (quasiEdge G q r).Adj a d) (h4 : (quasiEdge G q r).Adj b c')
    (h5 : (quasiEdge G q r).Adj b d) (h6 : (quasiEdge G q r).Adj c' d) : ∃ u, a = .inl u := by
  rcases a with u | i
  · exact ⟨u, rfl⟩
  exfalso
  have hbc := (quasiEdge G q r).ne_of_adj h4
  fin_cases i <;> rcases b with u | j <;> rcases c' with t | l <;>
    (try fin_cases j) <;> (try fin_cases l) <;>
    simp [h0Adj, h0Edges] at h1 h2 h4 <;>
    (try obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := h1) <;> (try obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := h2) <;>
    (try simp_all) <;> rcases d with w | k <;> (try fin_cases k) <;> simp_all [h0Adj, h0Edges]

/-- **Lemma C (Havel quasi-edge).** If `G − qr` is `K₄`-free and `c` is good on
`G − qr`, then replacing `qr` by `H₀` gives a `K₄`-free graph on which every proper
colouring extending `c` is good. -/
theorem quasiEdge_lemmaC (hqr : q ≠ r) {c : V → Fin 4} (hK : IsK4Free (delPair G q r))
    (hg : IsGoodColouring (delPair G q r) c) (c' : V ⊕ Fin 6 → Fin 4)
    (hext : ∀ u, c' (.inl u) = c u) :
    IsK4Free (quasiEdge G q r) ∧ IsGoodColouring (quasiEdge G q r) c' := by
  refine ⟨?_, ?_⟩
  · refine k4Free_of_old (old := fun p => ∃ u, p = .inl u)
      (fun a b c d h1 h2 h3 h4 h5 h6 => quasiEdge_K4_old hqr a b c d h1 h2 h3 h4 h5 h6) ?_
    rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ ⟨d, rfl⟩ h1 h2 h3 h4 h5 h6
    exact hK a b c d h1 h2 h3 h4 h5 h6
  · refine NoRainbowCycle.isGood (noRainbow_of_old (old := fun p => ∃ u, p = .inl u)
      (fun p p2 p3 p4 h1 h2 h3 h4 _ d2 _ _ d5 _ =>
        quasiEdge_cycle_old hqr p p2 p3 p4 h1 h2 h3 h4 (fun h => d2 (congrArg c' h))
          (fun h => d5 (congrArg c' h))) ?_)
    rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c'', rfl⟩ ⟨d, rfl⟩ h1 h2 h3 h4 e1 e2 e3 e4
    rw [hext] at e1 e2 e3 e4
    exact hg.noRainbow hK a b c'' d h1 h2 h3 h4 e1 e2 e3 e4

/-- Version for `K₄`-free `G`: `c` good on `G` is good on `G − qr`. -/
theorem quasiEdge_lemmaC' (hqr : q ≠ r) {c : V → Fin 4} (hK : IsK4Free G)
    (hg : IsGoodColouring G c) (c' : V ⊕ Fin 6 → Fin 4) (hext : ∀ u, c' (.inl u) = c u) :
    IsK4Free (quasiEdge G q r) ∧ IsGoodColouring (quasiEdge G q r) c' :=
  quasiEdge_lemmaC hqr (hK.mono (delPair_le G q r)) (hg.mono (delPair_le G q r) hK) c' hext

/-- The explicit colouring of `H₀`: `a=R, b=σ, c=Q, d=Q, e=R, f=φ`. -/
def h0Colour (c : V → Fin 4) (q r : V) (σ φ : Fin 4) : V ⊕ Fin 6 → Fin 4
  | .inl u => c u
  | .inr i => ![c r, σ, c q, c q, c r, φ] i

theorem h0Colour_proper {c : V → Fin 4} (hc : IsProperColouring (delPair G q r) c)
    (hQR : c q ≠ c r) {σ φ : Fin 4} (hσq : σ ≠ c q) (hσr : σ ≠ c r) (hφq : φ ≠ c q)
    (hφr : φ ≠ c r) : IsProperColouring (quasiEdge G q r) (h0Colour c q r σ φ) := by
  rintro (u|i) (v|j) h
  · exact hc h
  · simp only [quasiEdge_inl_inr] at h
    rcases h with ⟨rfl, hj | hj⟩ | ⟨rfl, hj | hj⟩ <;> subst hj <;>
      simp [h0Colour] <;> simp_all [eq_comm]
  · simp only [quasiEdge_inr_inl] at h
    rcases h with ⟨rfl, hi | hi⟩ | ⟨rfl, hi | hi⟩ <;> subst hi <;>
      simp [h0Colour] <;> simp_all [eq_comm]
  · simp only [quasiEdge_inr_inr] at h
    fin_cases i <;> fin_cases j <;> simp [h0Adj, h0Edges] at h <;>
      simp [h0Colour] <;> simp_all [eq_comm]

end WRPlanar
