import Circulation

/-!
# Example: the 7-vertex 3-sun quadrangulation

`K₄` with one vertex replaced by the smallest patch: the 3-sun on
`s m t p q w` (vertices `0 … 5`) plus a vertex `c = 6` adjacent to the three tips.
Its hexagon is the sum of the three induced 4-cycles `p m q c`, `q t w c`,
`w s p c`, so the circulation theorem shows it has no semi-transitive orientation
(hence is not word-representable). This also checks that the hypotheses of
`not_semiTransitivelyOrientable_of_sun_combination` are satisfiable.
-/

namespace WRPlanar

/-- Edge list of the 7-vertex 3-sun quadrangulation. -/
def sunQuadEdges : List (Fin 7 × Fin 7) :=
  [(0, 1), (1, 2), (2, 0), (3, 0), (3, 1), (4, 1), (4, 2), (5, 2), (5, 0),
    (6, 3), (6, 4), (6, 5)]

/-- The 7-vertex 3-sun quadrangulation. -/
def sunQuad : SimpleGraph (Fin 7) where
  Adj i j := (i, j) ∈ sunQuadEdges ∨ (j, i) ∈ sunQuadEdges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel sunQuad.Adj := fun i j =>
  inferInstanceAs (Decidable ((i, j) ∈ sunQuadEdges ∨ (j, i) ∈ sunQuadEdges))

theorem sunQuad_threeSun : IsThreeSun sunQuad 0 1 2 3 4 5 := by
  constructor <;> decide

/-- The three induced 4-cycles `p m q c`, `q t w c`, `w s p c`. -/
def sunQuadCycles : Fin 3 → Fin 4 → Fin 7 :=
  ![![3, 1, 4, 6], ![4, 2, 5, 6], ![5, 0, 3, 6]]

theorem sunQuadCycles_induced (i : Fin 3) :
    IsInducedFourCycle sunQuad (sunQuadCycles i 0) (sunQuadCycles i 1)
      (sunQuadCycles i 2) (sunQuadCycles i 3) := by
  fin_cases i <;> constructor <;> decide

theorem sunQuad_hexagon_chain :
    walkChain [(0 : Fin 7), 3, 1, 4, 2, 5] =
      ∑ i, (1 : ℤ) • walkChain [sunQuadCycles i 0, sunQuadCycles i 1,
        sunQuadCycles i 2, sunQuadCycles i 3] := by
  funext u v
  simp only [Fin.sum_univ_three, one_smul, Finset.sum_apply]
  revert u v
  decide

/-- The 7-vertex 3-sun quadrangulation is not semi-transitively orientable. -/
theorem sunQuad_not_semiTransitivelyOrientable : ¬ IsSemiTransitivelyOrientable sunQuad :=
  not_semiTransitivelyOrientable_of_sun_combination sunQuad_threeSun sunQuadCycles
    sunQuadCycles_induced (fun _ => 1) sunQuad_hexagon_chain

end WRPlanar
