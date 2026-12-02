import Basic
import Central
import Reductions
import Triangular
import Witness
import Symmetry
import Sandwich
import Heart

/-! Axiom check. Run: `lake env lean Axioms.lean`.
Every line should report at most `[propext, Classical.choice, Quot.sound]`.
Covers every theorem cited in the paper (appendix on the Lean formalization) and all other
theorems of the library (all `roots` in `lakefile.toml`). -/

#check @JacobsonConjecture.JacobsonConjecture
#check @JacobsonConjecture.BimoduleJC

-- Basic.lean
#print axioms JacobsonConjecture.jOmega_eq_bot_of_jacobson_mul_eq
#print axioms JacobsonConjecture.jacobson_mul_jOmega_eq_iff
#print axioms JacobsonConjecture.jacobsonConjecture_comm

-- Central.lean
#print axioms JacobsonConjecture.mul_mem_smul_top_left
#print axioms JacobsonConjecture.mul_mem_smul_top_right
#print axioms JacobsonConjecture.mul_mem_smul_top_mul
#print axioms JacobsonConjecture.mem_smulTopIdeal
#print axioms JacobsonConjecture.smulTopIdeal_mul_le
#print axioms JacobsonConjecture.smulTopIdeal_top
#print axioms JacobsonConjecture.pow_le_comap_pow
#print axioms JacobsonConjecture.exists_jacobson_pow_le_smulTopIdeal
#print axioms JacobsonConjecture.jacobson_pow_mul_le
#print axioms JacobsonConjecture.iInf_jacobson_pow_eq_bot_of_finite

-- Reductions.lean
#print axioms JacobsonConjecture.mul_add_one_eq_one_of_mem_bot
#print axioms JacobsonConjecture.exists_inv_mul_add_one
#print axioms JacobsonConjecture.op_mem_jacobson
#print axioms JacobsonConjecture.mem_opIdeal
#print axioms JacobsonConjecture.eq_bot_of_le_mul_jacobson
#print axioms JacobsonConjecture.jOmega_eq_bot_of_mul_jacobson_eq
#print axioms JacobsonConjecture.jacobson_pow_le_comap
#print axioms JacobsonConjecture.map_mem_jOmega
#print axioms JacobsonConjecture.jOmega_le_jacobson
#print axioms JacobsonConjecture.exists_minimal_counterexample
#print axioms JacobsonConjecture.map_subtype_smul_top
#print axioms JacobsonConjecture.jOmega_eq_bot_of_annihilator_transfer
#print axioms JacobsonConjecture.minimal_counterexample_bimodule_witness

-- Triangular.lean
#print axioms JacobsonConjecture.Tri.zero_a
#print axioms JacobsonConjecture.Tri.zero_m
#print axioms JacobsonConjecture.Tri.zero_c
#print axioms JacobsonConjecture.Tri.one_a
#print axioms JacobsonConjecture.Tri.one_m
#print axioms JacobsonConjecture.Tri.one_c
#print axioms JacobsonConjecture.Tri.add_a
#print axioms JacobsonConjecture.Tri.add_m
#print axioms JacobsonConjecture.Tri.add_c
#print axioms JacobsonConjecture.Tri.neg_a
#print axioms JacobsonConjecture.Tri.neg_m
#print axioms JacobsonConjecture.Tri.neg_c
#print axioms JacobsonConjecture.Tri.sub_a
#print axioms JacobsonConjecture.Tri.sub_m
#print axioms JacobsonConjecture.Tri.sub_c
#print axioms JacobsonConjecture.Tri.mul_a
#print axioms JacobsonConjecture.Tri.mul_m
#print axioms JacobsonConjecture.Tri.mul_c
#print axioms JacobsonConjecture.Tri.natCast_a
#print axioms JacobsonConjecture.Tri.natCast_m
#print axioms JacobsonConjecture.Tri.natCast_c
#print axioms JacobsonConjecture.Tri.intCast_a
#print axioms JacobsonConjecture.Tri.intCast_m
#print axioms JacobsonConjecture.Tri.intCast_c
#print axioms JacobsonConjecture.Tri.toProd_injective
#print axioms JacobsonConjecture.Tri.inM_a
#print axioms JacobsonConjecture.Tri.inM_m
#print axioms JacobsonConjecture.Tri.inM_c
#print axioms JacobsonConjecture.Tri.inM_zero
#print axioms JacobsonConjecture.Tri.inM_add
#print axioms JacobsonConjecture.Tri.inM_injective
#print axioms JacobsonConjecture.Tri.inM_mul_inC
#print axioms JacobsonConjecture.Tri.mem_jacobson_of
#print axioms JacobsonConjecture.Tri.inM_mem_jacobson
#print axioms JacobsonConjecture.Tri.inC_mem_jacobson
#print axioms JacobsonConjecture.Tri.inM_mem_jacobson_pow
#print axioms JacobsonConjecture.Tri.diag_smul_eq
#print axioms JacobsonConjecture.Tri.isNoetherianRing
#print axioms JacobsonConjecture.Tri.isNoetherianRing_op
#print axioms JacobsonConjecture.bimoduleJC_of_jacobsonConjecture
#print axioms JacobsonConjecture.jacobsonConjecture_of_bimoduleJC
#print axioms JacobsonConjecture.jacobsonConjecture_iff_bimoduleJC

-- Witness.lean
#print axioms JacobsonConjecture.eq_zero_of_mem_inter_mul
#print axioms JacobsonConjecture.not_principal_cofinal
#print axioms JacobsonConjecture.mem_annChain
#print axioms JacobsonConjecture.le_annChain
#print axioms JacobsonConjecture.annChain_le_succ
#print axioms JacobsonConjecture.annChain_mono
#print axioms JacobsonConjecture.exists_stable_annChain
#print axioms JacobsonConjecture.jOmega_eq_bot_of_JT

-- Symmetry.lean
#print axioms JacobsonConjecture.mem_jacobson_of_forall_left_inv
#print axioms JacobsonConjecture.mem_jacobson_op_iff
#print axioms JacobsonConjecture.unop_mem_jacobson
#print axioms JacobsonConjecture.op_mem_jacobson_pow_iff
#print axioms JacobsonConjecture.op_mem_jOmega_iff
#print axioms JacobsonConjecture.jOmega_op_eq_bot_iff
#print axioms JacobsonConjecture.jOmega_eq_bot_of_annihilator_transfer_right
#print axioms JacobsonConjecture.jOmega_eq_bot_of_twoSided_AR
#print axioms JacobsonConjecture.jOmega_eq_bot_of_twoSided_AR_left
#print axioms JacobsonConjecture.eq_bot_of_le_mul_add_mul
#print axioms JacobsonConjecture.pow_jacobson_ne_succ
#print axioms JacobsonConjecture.jacobson_pow_inf_dichotomy

-- Sandwich.lean
#print axioms JacobsonConjecture.mem_jacobson_subring
#print axioms JacobsonConjecture.coe_mem_jacobson_pow
#print axioms JacobsonConjecture.leftAR_subring

-- Heart.lean
#print axioms JacobsonConjecture.mem_lann
#print axioms JacobsonConjecture.lann_heart_prime
#print axioms JacobsonConjecture.heart_le_jOmega
#print axioms JacobsonConjecture.jOmega_ne_bot_iff_of_heart
