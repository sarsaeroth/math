import Sec1Bounds
import Sec1Spectral
import Step1SE
import Step2Fresh
import Step3Seed
import Rcut
import ExistenceLift
import Sec2SDP
import Sec4Conference
import Sec56Paley
import ConfWeighing
import ConfParity
import ConfQuotient
import ConfCube
import ConfRefinement
import ConfSmall

/-! Axiom check. Run: `lake env lean Axioms.lean`.
Every line should report exactly `[propext, Classical.choice, Quot.sound]`.
Covers every theorem cited in the paper (appendix "What is formalised in Lean") and all other
theorems and lemmas of the library (all `roots` in `lakefile.toml`). -/

-- Sec1Bounds.lean
#print axioms QuadSec1.update_eq
#print axioms QuadSec1.Q_update
#print axioms QuadSec1.Q_convex
#print axioms QuadSec1.cube_bound
#print axioms QuadSec1.polarization
#print axioms QuadSec1.bilinear_bound
#print axioms QuadSec1.eig_cube
#print axioms QuadSec1.gauss_diag
#print axioms QuadSec1.gauss_diff
#print axioms QuadSec1.arcsin_sub_ge
#print axioms QuadSec1.rounding_cross

-- Sec1Spectral.lean
#print axioms QuadSec1.cubeBound_of_M
#print axioms QuadSec1.CubeBound.nonneg
#print axioms QuadSec1.trace_fourth_le
#print axioms QuadSec1.trace_fourth_le_M
#print axioms QuadSec1.trace_pow_four
#print axioms QuadSec1.complex_bilin_le
#print axioms QuadSec1.norm_phi
#print axioms QuadSec1.abs_sgnc_le
#print axioms QuadSec1.phi_half
#print axioms QuadSec1.norm_phi_le_one
#print axioms QuadSec1.norm_phi_re_one
#print axioms QuadSec1.norm_phi_re_zero
#print axioms QuadSec1.abs_le_one_of_unit
#print axioms QuadSec1.bilin_sq_le
#print axioms QuadSec1.bilin_sq_le_general
#print axioms QuadSec1.bilin_sq_le_M

-- Step1SE.lean
#print axioms QuadStep1SE.theta_collapse
#print axioms QuadStep1SE.divfree_value

-- Step2Fresh.lean
#print axioms QuadStep2.flip_decomp
#print axioms QuadStep2.flip_odd
#print axioms QuadStep2.flip_split
#print axioms QuadStep2.rademacher_ibp
#print axioms QuadStep2.sign_sum_neg
#print axioms QuadStep2.two_path_matrix
#print axioms QuadStep2.link_weight

-- Step3Seed.lean
#print axioms QuadStep3.label_weight_neg
#print axioms QuadStep3.label_weight
#print axioms QuadStep3.swap_decomp
#print axioms QuadStep3.label_sq
#print axioms QuadStep3.label_sq_real
#print axioms QuadStep3.label_mixed
#print axioms QuadStep3.cross_avg
#print axioms QuadStep3.cross_influence

-- Rcut.lean
#print axioms Quadratic.Rcut.g_ge
#print axioms Quadratic.Rcut.g_le
#print axioms Quadratic.Rcut.g_sq_le
#print axioms Quadratic.Rcut.offdiag_le_half
#print axioms Quadratic.Rcut.sub_sin_nonneg_le
#print axioms Quadratic.Rcut.abs_sub_sin_le
#print axioms Quadratic.Rcut.pi_cube_lt
#print axioms Quadratic.Rcut.margin_alpha
#print axioms Quadratic.Rcut.pi_cube_lt'
#print axioms Quadratic.Rcut.margin_one
#print axioms Quadratic.Rcut.lift_threshold
#print axioms Quadratic.Rcut.pos_part_sq_add_le
#print axioms Quadratic.Rcut.row_cubic_le
#print axioms Quadratic.Rcut.margin_row

-- ExistenceLift.lean
#print axioms Quadratic.Existence.block_split
#print axioms Quadratic.Existence.bil_transpose
#print axioms Quadratic.Existence.lift_decomp
#print axioms Quadratic.Existence.double_swap

-- Sec2SDP.lean
#print axioms Quadratic.Sec2.interp_one
#print axioms Quadratic.Sec2.interp_abs
#print axioms Quadratic.Sec2.sq_diag
#print axioms Quadratic.Sec2.tensor_square
#print axioms Quadratic.Sec2.block_hadamard
#print axioms Quadratic.Sec2.block_hadamard_eig

-- Sec4Conference.lean
#print axioms QuadSec4.mulVec_self_dot
#print axioms QuadSec4.dot_comm_mulVec
#print axioms QuadSec4.plus_sq
#print axioms QuadSec4.minus_sq
#print axioms QuadSec4.conf_uncertainty_plus
#print axioms QuadSec4.conf_uncertainty_minus
#print axioms QuadSec4.conf_sum
#print axioms QuadSec4.conf_trace_four
#print axioms QuadSec4.diag_boolean
#print axioms QuadSec4.cosh_tanh_expand
#print axioms QuadSec4.union_bound_threshold

-- Sec56Paley.lean
#print axioms Quadratic.Sec56.chi_base_3
#print axioms Quadratic.Sec56.chi_base_5
#print axioms Quadratic.Sec56.C3_symm
#print axioms Quadratic.Sec56.C3_conf
#print axioms Quadratic.Sec56.C3_eig
#print axioms Quadratic.Sec56.C3_value
#print axioms Quadratic.Sec56.C5_symm
#print axioms Quadratic.Sec56.C5_conf
#print axioms Quadratic.Sec56.chi_base_7
#print axioms Quadratic.Sec56.C7_eig
#print axioms Quadratic.Sec56.C7_value
#print axioms Quadratic.Sec56.C5_eig

-- Conf*.lean

open Quadratic.Conference Quadratic.Conference.Cube

#print axioms sum_field_sq
#print axioms deficit_identity
#print axioms deficit_eq_projection
#print axioms form_le_of_sq
#print axioms field_eq_of_form_eq
#print axioms eigen_of_form_eq
#print axioms odd_mul_odd_nonneg
#print axioms odd_sq_bound
#print axioms odd_sq_bound_eq_iff
#print axioms two_valued_count
#print axioms row_sq_sum
#print axioms field_modEq
#print axioms form_bound
#print axioms form_bound_eq_iff
#print axioms sum_sum_split
#print axioms form_eq_two_halfForm
#print axioms halfForm_modEq
#print axioms halfForm_odd
#print axioms conf_form_bound
#print axioms halfForm_le_of_four_sq_add_one
#print axioms square_order_deficit
#print axioms sgnPart_cancel
#print axioms quot_entry
#print axioms quot_int
#print axioms quot_sq
#print axioms sgnPart_gram
#print axioms quot_gram
#print axioms quot_K_symm
#print axioms quot_form
#print axioms quot_field
#print axioms quot_sum_field
#print axioms quot_deficit
#print axioms cell_size_eq
#print axioms diag_comm_const
#print axioms two_orbit
#print axioms two_orbit_symm
#print axioms two_orbit_value
#print axioms two_orbit_value_abs
#print axioms switch_rowsum
#print axioms switch_symm
#print axioms switch_sq
#print axioms symeq_iff
#print axioms symeq_rowsum
#print axioms symeq_count
#print axioms symeq_parity
#print axioms symeq_quotient_sq
#print axioms no_symeq_four_sq_add_one
#print axioms Γ_sq
#print axioms Γ_anticomm
#print axioms Γ_transpose
#print axioms Γ_par_anticomm
#print axioms Γw_sq
#print axioms Acube_sq
#print axioms Acube_transpose
#print axioms Acube_ternary
#print axioms Acube_cons
#print axioms card_V
#print axioms cube_field_modEq
#print axioms cube_sum_field_sq
#print axioms cube_form_bound
#print axioms cube_form_bound_eq_iff
#print axioms form_eq_negEdges
#print axioms Fcube_bound
#print axioms Fcube_spectral
#print axioms Γ_form_A
#print axioms dvd_two_pow_of_eigen
#print axioms pow_four_of_spectral_attained
#print axioms pair_refinement
#print axioms pair_sq
#print axioms pair_anticomm
#print axioms four_signs
#print axioms refined_boolean
#print axioms perfect_code_boolean
#print axioms Γw_cons_mulVec
#print axioms code_eigen
#print axioms η3_code
#print axioms A4_u4
#print axioms u4_sign
#print axioms u4_refined_boolean
#print axioms F4
#print axioms η7_code
#print axioms u8_sign
#print axioms w8_norm
#print axioms Γw_u8
