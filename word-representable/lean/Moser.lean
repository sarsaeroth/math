import GoodBasics

/-!
# The Moser spindle

Vertices `h a₁ b₁ t₁ a₂ b₂ t₂ = 0 … 6`; diamonds `h a₁ b₁ t₁` and `h a₂ b₂ t₂`
joined by `t₁t₂`.

* `moser_tame`: the face-tame colouring `0,2,1,0,2,3,1` of Lemma E is proper and
  good, and the two 5-faces `h a₁ t₁ t₂ a₂`, `h b₁ t₁ t₂ b₂` (closed walks of the
  graph) see at most three colours.
* `moser_thm2`: the colouring `0,1,2,0,2,3,1` of Theorem 2 is proper and good too.
* `moser_K4Free`.
-/

set_option linter.flexible false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

namespace WRPlanar

/-- Edge list of the Moser spindle. -/
def moserEdges : List (Fin 7 × Fin 7) :=
  [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (0, 4), (0, 5), (4, 5), (4, 6), (5, 6), (3, 6)]

/-- The Moser spindle. -/
def moser : SimpleGraph (Fin 7) where
  Adj i j := (i, j) ∈ moserEdges ∨ (j, i) ∈ moserEdges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel moser.Adj := fun i j =>
  inferInstanceAs (Decidable ((i, j) ∈ moserEdges ∨ (j, i) ∈ moserEdges))

instance (c : Fin 7 → Fin 4) : Decidable (IsProperColouring moser c) := by
  unfold IsProperColouring; infer_instance

instance (c : Fin 7 → Fin 4) : Decidable (NoRainbowCycle moser c) := by
  unfold NoRainbowCycle; infer_instance

instance : Decidable (IsK4Free moser) := by
  unfold IsK4Free; infer_instance

/-- Face-tame colouring of Lemma E: `h,a₁,b₁,t₁,a₂,b₂,t₂ ↦ 0,2,1,0,2,3,1`. -/
def moserTame : Fin 7 → Fin 4 := ![0, 2, 1, 0, 2, 3, 1]

/-- Colouring used in Theorem 2: `0,1,2,0,2,3,1`. -/
def moserThm2 : Fin 7 → Fin 4 := ![0, 1, 2, 0, 2, 3, 1]

/-- The two 5-faces as vertex lists. -/
def moserFace1 : List (Fin 7) := [0, 1, 3, 6, 4]
def moserFace2 : List (Fin 7) := [0, 2, 3, 6, 5]

theorem moser_K4Free : IsK4Free moser := by decide

/-- A list is a closed walk of `moser`. -/
def IsClosedWalk (l : List (Fin 7)) : Prop := (l ++ l.take 1).IsChain moser.Adj

theorem moser_tame :
    IsProperColouring moser moserTame ∧ IsGoodColouring moser moserTame ∧
      IsClosedWalk moserFace1 ∧ IsClosedWalk moserFace2 ∧
      (moserFace1.map moserTame).toFinset.card ≤ 3 ∧
      (moserFace2.map moserTame).toFinset.card ≤ 3 := by
  refine ⟨by decide, NoRainbowCycle.isGood (by decide), ?_, ?_, by decide, by decide⟩ <;>
    simp [IsClosedWalk, moserFace1, moserFace2] <;> decide

theorem moser_thm2 : IsProperColouring moser moserThm2 ∧ IsGoodColouring moser moserThm2 :=
  ⟨by decide, NoRainbowCycle.isGood (by decide)⟩

end WRPlanar
