import QuasiEdge

/-!
# `𝒯₁` and `𝒯₂` on the `K₄` base (Havel's `H₁`)

Colour `K₄ = {q,r,s,t} = {0,1,2,3}` by the identity, replace `qr` by `H₀` with
`σ = 2, φ = 3`, then replace `st` by a second `H₀` with `σ' = 0, φ' = 1`.
The surviving 4-cycle `q s r t` has opposite colour pairs `{0,1}`, `{2,3}`, so it
is not bad. By Lemma C both graphs are `K₄`-free with proper good colourings.
The second graph is Havel's `H₁` (16 vertices).
-/

set_option linter.flexible false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

namespace WRPlanar

instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (q r : V) :
    DecidableRel (delPair G q r).Adj := fun u v =>
  inferInstanceAs (Decidable (G.Adj u v ∧ ¬ (u = q ∧ v = r) ∧ ¬ (u = r ∧ v = q)))

instance (c : Fin 4 → Fin 4) : Decidable (IsGoodColouring (delPair (⊤ : SimpleGraph (Fin 4)) 0 1) c) := by
  unfold IsGoodColouring; infer_instance

instance (c : Fin 4 → Fin 4) :
    Decidable (IsProperColouring (delPair (⊤ : SimpleGraph (Fin 4)) 0 1) c) := by
  unfold IsProperColouring; infer_instance

instance : Decidable (IsK4Free (delPair (⊤ : SimpleGraph (Fin 4)) 0 1)) := by
  unfold IsK4Free; infer_instance

/-- `K₄` with `qr = 01` replaced by `H₀` (the smallest `𝒯₁` graph on `K₄`). -/
def tw1K4 : SimpleGraph (Fin 4 ⊕ Fin 6) := quasiEdge ⊤ 0 1

/-- Its colouring: `K₄` by the identity, `H₀` with `σ = 2, φ = 3`. -/
def tw1K4Colour : Fin 4 ⊕ Fin 6 → Fin 4 := h0Colour id 0 1 2 3

theorem tw1K4_good : IsK4Free tw1K4 ∧ IsProperColouring tw1K4 tw1K4Colour ∧
    IsGoodColouring tw1K4 tw1K4Colour := by
  have hK : IsK4Free (delPair (⊤ : SimpleGraph (Fin 4)) 0 1) := by decide
  have hg : IsGoodColouring (delPair (⊤ : SimpleGraph (Fin 4)) 0 1) id := by decide
  have hp : IsProperColouring (delPair (⊤ : SimpleGraph (Fin 4)) 0 1) id := by decide
  obtain ⟨h1, h2⟩ := quasiEdge_lemmaC (by decide) hK hg tw1K4Colour (fun _ => rfl)
  exact ⟨h1, h0Colour_proper hp (by decide) (by decide) (by decide) (by decide) (by decide), h2⟩

/-- Havel's `H₁`: additionally replace `st = 23` by `H₀` (a `𝒯₂` graph on `K₄`). -/
def havelH1 : SimpleGraph ((Fin 4 ⊕ Fin 6) ⊕ Fin 6) := quasiEdge tw1K4 (.inl 2) (.inl 3)

/-- Its colouring: the second `H₀` with `σ' = 0, φ' = 1`. -/
def havelH1Colour : (Fin 4 ⊕ Fin 6) ⊕ Fin 6 → Fin 4 := h0Colour tw1K4Colour (.inl 2) (.inl 3) 0 1

theorem havelH1_good : IsK4Free havelH1 ∧ IsProperColouring havelH1 havelH1Colour ∧
    IsGoodColouring havelH1 havelH1Colour := by
  obtain ⟨hK, hp, hg⟩ := tw1K4_good
  have hle := delPair_le tw1K4 (.inl 2) (.inl 3)
  obtain ⟨h1, h2⟩ := quasiEdge_lemmaC (G := tw1K4) (by simp) (hK.mono hle) (hg.mono hle hK)
    havelH1Colour (fun _ => rfl)
  exact ⟨h1, h0Colour_proper (hp.mono hle) (by decide) (by decide) (by decide) (by decide)
    (by decide), h2⟩

/-- Hence Havel's `H₁` is semi-transitively orientable (Lemma A). -/
theorem havelH1_semiTransitive : IsSemiTransitivelyOrientable havelH1 :=
  isSemiTransitivelyOrientable_of_goodColouring havelH1_good.2.1 havelH1_good.2.2

end WRPlanar
