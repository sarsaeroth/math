import Challenge
import GompertzIdentity
import LinearFormsCriterion
import Aptekarev
import Stieltjes
import NoGoDescent
import ValueGroup

/-! Axiom check for every main theorem. Run: `lake env lean Axioms.lean`.
Each should report only `propext`, `Classical.choice`, `Quot.sound`. -/

-- Challenge.lean
#print axioms EulerMascheroni.aptekarevStatement_of_rivoalStatement
-- GompertzIdentity.lean
#print axioms EulerMascheroni.eulerMascheroni_eq_ein_sub_e1
#print axioms EulerMascheroni.gompertzConstant_eq_exp_mul_e1One
#print axioms EulerMascheroni.eulerMascheroni_add_gompertz_div_exp
#print axioms EulerMascheroni.hasSum_einOne
#print axioms EulerMascheroni.hasSum_eulerMascheroni_add_gompertz_div_exp
#print axioms EulerMascheroni.gompertzConstant_pos
#print axioms EulerMascheroni.gompertzConstant_lt_one
-- LinearFormsCriterion.lean
#print axioms EulerMascheroni.no_relation_of_linearForms
#print axioms EulerMascheroni.aptekarevStatement_of_linearForms
-- Aptekarev.lean
#print axioms EulerMascheroni.Rivoal.I_eq_form
#print axioms EulerMascheroni.Rivoal.I_eq_series
#print axioms EulerMascheroni.Rivoal.goodLinearForms
#print axioms EulerMascheroni.aptekarevStatement_holds
-- Stieltjes.lean
#print axioms EulerMascheroni.Stieltjes.det_eq
#print axioms EulerMascheroni.Stieltjes.form_eq
#print axioms EulerMascheroni.Stieltjes.form_dvd
#print axioms EulerMascheroni.Stieltjes.lattice_iff
-- NoGoDescent.lean
#print axioms EulerMascheroni.NoGo.mem_range_of_smul_sub_eq_poly
#print axioms EulerMascheroni.NoGo.mem_range_of_not_rational
#print axioms EulerMascheroni.NoGo.isAlgebraic_of_not_rational
-- ValueGroup.lean
#print axioms EulerMascheroni.ValueGroup.factorial_mul_harmonic_eq
#print axioms EulerMascheroni.ValueGroup.factorial_mul_harmonic_isInt
#print axioms EulerMascheroni.ValueGroup.deriv_Gamma_nat_mem
