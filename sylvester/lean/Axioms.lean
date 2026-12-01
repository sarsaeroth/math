import Witness
import C7
import BP
import F0
import LemmaM
import Minkowski
import G1
import Sublattice
import NW
import Omega4
import Sylvester
import MovingTarget
import Inv
import Sieve
import Omega6
import Additive
import MSslack
import Cyc
import Matthews
import Residues
import SSE
import Tcirc
import LemmaF
import Prop5
import PastenC2
import FactK
import B10
import Opt
import Bookkeeping
import Arith

/-! Axiom check for every main theorem. Run: `lake env lean Axioms.lean`.
Each should report only `propext`, `Classical.choice`, `Quot.sound` (or a subset). -/

#print axioms NonWieferich.witness_orderOf
#print axioms NonWieferich.witness_dvd_sub_one
#print axioms NonWieferich.witness_two_mul_dvd
#print axioms NonWieferich.witness_ge
#print axioms NonWieferich.witness_mod24
#print axioms NonWieferich.G_coprime
#print axioms NonWieferich.sophieGermain_dvd_G
#print axioms NonWieferich.exists_pow_eq_of_pow_eq_one
#print axioms NonWieferich.G_eq_one_of_mersenne_prime
#print axioms NonWieferich.G_eq_one_of_half_prime
#print axioms NonWieferich.G_eq_one_iff_gcd
#print axioms NonWieferich.gcdUpTo_eq_gcdPrimesUpTo
#print axioms NonWieferich.exists_gcdUpTo_eq_one
#print axioms NonWieferich.bp_spec
#print axioms NonWieferich.bp_prime
#print axioms NonWieferich.bp_isLeast_prime
#print axioms NonWieferich.three_le_bp
#print axioms NonWieferich.bp_eq_three_iff
#print axioms NonWieferich.lt_bp_iff_witness
#print axioms NonWieferich.IsWitness.orderOf_two
#print axioms NonWieferich.IsWitness.lt
#print axioms NonWieferich.IsWitness.two_mul_dvd
#print axioms NonWieferich.IsWitness.mem_powers_two
#print axioms NonWieferich.IsWitness.eq_of_witness
#print axioms NonWieferich.card_ker_pow
#print axioms NonWieferich.mem_ker_pow_iff
#print axioms NonWieferich.nEll_spec
#print axioms NonWieferich.nEll_prime
#print axioms NonWieferich.nEll_le_bp
#print axioms NonWieferich.exists_nEll_eq_bp
#print axioms NonWieferich.F0_subgroup
#print axioms NonWieferich.F0
#print axioms NonWieferich.exists_small_relation
#print axioms NonWieferich.witness_lt_six_pow
#print axioms NonWieferich.witness_log_lt
#print axioms NonWieferich.G_eq_one_of_rough
#print axioms NonWieferich.E_subset_E24
#print axioms NonWieferich.E24_good_of_bound
#print axioms NonWieferich.E24_good
#print axioms NonWieferich.E_good
#print axioms NonWieferich.volume_hexagon_ge
#print axioms NonWieferich.height_le_of_mem
#print axioms NonWieferich.hexagon_convex
#print axioms NonWieferich.hexagon_compact
#print axioms NonWieferich.exists_short_vector
#print axioms NonWieferich.log_max_uE_vE
#print axioms NonWieferich.lemmaM
#print axioms NonWieferich.witness_log_lt_cM
#print axioms NonWieferich.E24_good_cM
#print axioms NonWieferich.E_good_cM
#print axioms G1.card_points
#print axioms G1.card_points_orth
#print axioms G1.latt_index
#print axioms G1.G1_count
#print axioms G1.G1_three
#print axioms G1.G1_two
#print axioms NonWieferich.index_prime_classify
#print axioms NonWieferich.minkowski_index_prime
#print axioms NonWieferich.lemmaM_index_prime
#print axioms NonWieferich.lte
#print axioms NonWieferich.dvd_two_pow_sub_one_iff
#print axioms NonWieferich.mem_E_iff
#print axioms NonWieferich.E_of_finite
#print axioms NonWieferich.not_mem_E_of_infinite
#print axioms NonWieferich.F_infinite_iff_no_progression
#print axioms NonWieferich.chain_step
#print axioms NonWieferich.sdc2d
#print axioms NonWieferich.pow_dvd_leibniz
#print axioms NonWieferich.additive_a
#print axioms NonWieferich.not_square
#print axioms NonWieferich.not_cube
#print axioms NonWieferich.square_or_cube_of_powerful
#print axioms NonWieferich.omega4
#print axioms Sylvester.sylv_succ_sub_one
#print axioms Sylvester.sylv_succ_sub_one_prod
#print axioms Sylvester.four_mul_sub_three
#print axioms Sylvester.sylv_modEq_one
#print axioms Sylvester.sylv_coprime
#print axioms Sylvester.three_dvd_sylv_iff
#print axioms Sylvester.orderOf_sylv_eq_six
#print axioms Sylvester.six_dvd_pred
#print axioms Sylvester.sylv_ne_mod
#print axioms Sylvester.sylv_ne_one_mod
#print axioms Sylvester.two_mul_le
#print axioms Sylvester.sylv_mod_eight
#print axioms Sylvester.sylv_mod_nine
#print axioms Sylvester.fq_mul
#print axioms Sylvester.fq_tp
#print axioms Sylvester.fq_sum
#print axioms Sylvester.fq_valuation
#print axioms Sylvester.chain_rule
#print axioms Sylvester.Gam_congr
#print axioms Sylvester.AB_congr
#print axioms Sylvester.delta_orbit
#print axioms Sylvester.moving_target
#print axioms Sylvester.moving_target_generic
#print axioms Sylvester.critical_sq
#print axioms Sylvester.critical_orbit
#print axioms Sylvester.bad_lift
#print axioms Sylvester.bad_lift_iff
#print axioms Inv.subgroup_eq_of_card_eq
#print axioms Inv.inv_lemma
#print axioms Inv.realisation
#print axioms SieveWall.key_ineq
#print axioms SieveWall.sieve_wall
#print axioms SieveWall.sieve_wall_two
#print axioms SieveWall.isP2_of_omega
#print axioms NonWieferich.C2d_unique
#print axioms NonWieferich.supNorm_smul
#print axioms NonWieferich.sdc2_aux
#print axioms NonWieferich.sdc2d_unique
#print axioms NonWieferich.count_of_exists
#print axioms NonWieferich.omega4_count
#print axioms NonWieferich.not_odd_pow
#print axioms NonWieferich.peel
#print axioms NonWieferich.powerful_six
#print axioms NonWieferich.omega6
#print axioms NonWieferich.omega6_count
#print axioms NonWieferich.omega6_b
#print axioms NonWieferich.leibniz_mod
#print axioms NonWieferich.additive_b
#print axioms NonWieferich.additive_c
#print axioms NonWieferich.gcd_dvd_leibniz
#print axioms NonWieferich.Q_dvd_gcd
#print axioms NonWieferich.MSslack_a
#print axioms NonWieferich.MSslack_b
#print axioms NonWieferich.prod_Phi2
#print axioms NonWieferich.eq_of_divisor_sums
#print axioms NonWieferich.sum_predicted
#print axioms NonWieferich.cyc_valuation
#print axioms NonWieferich.cyc_valuation_e
#print axioms NonWieferich.cyc_valuation_eqa
#print axioms NonWieferich.cyc_valuation_zero
#print axioms NonWieferich.primitive_part
#print axioms NonWieferich.nonprimitive_part
#print axioms NonWieferich.tower
#print axioms NonWieferich.exists_mem_Hbox
#print axioms NonWieferich.mem_Hbox_or_neg
#print axioms NonWieferich.sum_Hbox
#print axioms NonWieferich.height_le_abs
#print axioms NonWieferich.log_uv_lt
#print axioms NonWieferich.matthews
#print axioms NonWieferich.matthews_pow
#print axioms Sylvester.mem_of_prime_powers
#print axioms Sylvester.exists_odd_exp_three_mod_four
#print axioms Sylvester.mod12_of_three_mod_four
#print axioms Sylvester.exists_exp_mod_nine
#print axioms Sylvester.dichotomy_count
#print axioms Sylvester.sse_core
#print axioms Sylvester.sse_a
#print axioms Inv.inv_invariant
#print axioms Inv.inv_orderOf_kthPower
#print axioms G1.exists_latt_eq
#print axioms NonWieferich.dvd_G_mul_pred
#print axioms NonWieferich.logRadG_eq_log_prod
#print axioms NonWieferich.Tcirc_ge
#print axioms NonWieferich.lemmaF_core
#print axioms NonWieferich.lemmaF
#print axioms NonWieferich.sq_dvd_two_three_iff
#print axioms NonWieferich.sq_dvd_two_three_sub_one_iff
#print axioms NonWieferich.prop5a
#print axioms NonWieferich.prop5a_padicVal
#print axioms NonWieferich.psiStar_identity
#print axioms NonWieferich.psiStar_mem
#print axioms NonWieferich.kernel_mem
#print axioms NonWieferich.det_identity
#print axioms NonWieferich.two_p_smul_mem_span
#print axioms NonWieferich.alpha_zero_multiple
#print axioms NonWieferich.alpha_bound
#print axioms NonWieferich.C2d_min_norm
#print axioms NonWieferich.mem_M_support
#print axioms NonWieferich.wEll_pos
#print axioms NonWieferich.two_le_wEll_iff
#print axioms NonWieferich.B10_sum_le_M
#print axioms NonWieferich.B10_two_theta
#print axioms NonWieferich.B10b_w
#print axioms NonWieferich.B10b
#print axioms NonWieferich.factK_general
#print axioms NonWieferich.factK
#print axioms NonWieferich.two_dvd_iEll
#print axioms NonWieferich.dvd_cyclotomic_iff_orderOf
#print axioms NonWieferich.lemma4a
#print axioms Sylvester.lem_opt
#print axioms Sylvester.lem_opt_floor
#print axioms Sylvester.lem_opt_general
#print axioms Sylvester.opt_on_line
#print axioms Sylvester.thetaStar_ge
#print axioms Sylvester.Xi_scale
#print axioms Sylvester.lem_opt_floor_delta
#print axioms Sylvester.coeff_gt
#print axioms Sylvester.theta1_mem
#print axioms Sylvester.theta2_mem
#print axioms Sylvester.theta2_ge
#print axioms Sylvester.theta_order
#print axioms Sylvester.theta2_add_lt
#print axioms Sylvester.exp_case1
#print axioms Sylvester.rpow_case1
#print axioms Sylvester.exp_case2
#print axioms Sylvester.rpow_case2
#print axioms Sylvester.exp_case2'
#print axioms Sylvester.exists_delta_eps'
#print axioms Sylvester.exists_delta_eps
#print axioms Sylvester.exists_delta_eps_Q
#print axioms Sylvester.hb2_identity
#print axioms Sylvester.hb2_exp_le
#print axioms Sylvester.hb2_coeff_le
#print axioms Sylvester.hb2_choice
#print axioms Sylvester.hb2_exponent
#print axioms Sylvester.coords_coprime
#print axioms Sylvester.coords_gcd_eq_one
#print axioms Sylvester.root_bound_snd
#print axioms Sylvester.root_bound
#print axioms Sylvester.root_bound_of_coeff_le
