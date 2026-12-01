import CharSum
import LinearForms
import Isotypic
import TheoremA
import WeightSep
import TheoremB

/-! Axiom check. Run: `lake env lean Axioms.lean`.
Every line should report exactly `[propext, Classical.choice, Quot.sound]`.
Covers every theorem cited in the paper (appendix "What is formalised in Lean") and all other
theorems of the library (all `roots` in `lakefile.toml`). -/

-- CharSum.lean
#print axioms CatalanFF.parity_bracket

-- LinearForms.lean
#print axioms CatalanFF.linSubst_injective
#print axioms CatalanFF.algebraicIndependent_linearForms
#print axioms CatalanFF.shiftSubst_injective
#print axioms CatalanFF.algebraicIndependent_shiftedLinearForms

-- Isotypic.lean
#print axioms CatalanFF.sum_char_ratio
#print axioms CatalanFF.isoProj_apply
#print axioms CatalanFF.isoProj_isotypic
#print axioms CatalanFF.rho_isoProj
#print axioms CatalanFF.isoProj_period_eq_zero
#print axioms CatalanFF.linearIndependent_isotypic

-- TheoremA.lean
#print axioms CatalanFF.linearIndependent_option_rows
#print axioms CatalanFF.theoremA

-- WeightSep.lean
#print axioms CatalanFF.addPoly_eq_zero_of_vanish

-- TheoremB.lean
#print axioms CatalanFF.kbar_rows_of_isotypic
#print axioms CatalanFF.linearIndependent_of_blocks
#print axioms CatalanFF.theoremB
