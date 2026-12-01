import LaiSprang
import Robertson
import Base3
import Classical
import Quadratic

/-! Axiom check for every main theorem. Run: `lake env lean Axioms.lean`.
Each should report only `propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms LaiSprang.Setup.prop23
#print axioms LaiSprang.lai_sprang_t
#print axioms LaiSprang.descend
#print axioms LaiSprang.lai_sprang_K
#print axioms LaiSprang.lai_sprang_laurent
#print axioms LaiSprang.lam_functional
#print axioms LaiSprang.lam_unique
#print axioms LaiSprang.robertson
#print axioms LaiSprang.lai_sprang_P
#print axioms LaiSprang.Base3.base_case_periodic
#print axioms LaiSprang.Base3.base3_prop23_fails
#print axioms Littlewood.Classical.mul_mem
#print axioms Littlewood.Classical.spacing_card
#print axioms Littlewood.Classical.level_sets_fill
#print axioms Littlewood.Classical.littlewood_of_sparse
#print axioms Littlewood.Classical.slice_iff
#print axioms LaiSprang.no_setup_char_two
#print axioms Littlewood.Classical.branch_mem
#print axioms Littlewood.Classical.scale_mem
#print axioms Littlewood.Classical.rect_meets
#print axioms Littlewood.Classical.rect_misses
#print axioms Littlewood.Classical.littlewood_fails_iff
#print axioms Littlewood.Quadratic.EO_invariant
#print axioms Littlewood.Quadratic.EO_return
#print axioms Littlewood.Quadratic.character_bound
