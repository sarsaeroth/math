import ClassEq
import CrystFinite
import ItemsTelescoping
import KroneckerSmall
import SphenicCongruence
import SplitExt
import SylowPrime
import SylowUnion
import TYConverse

/-! Axiom check. Run: `lake env lean Axioms.lean`.
Every line should report `[propext, Classical.choice, Quot.sound]` or a subset.
Covers every theorem and lemma of the library (all `roots` in `lakefile.toml`). -/

-- ClassEq.lean
#print axioms Egyptian.ClassEq.carrier_mk_eq_conjugatesOf
#print axioms Egyptian.ClassEq.classSize_eq_index
#print axioms Egyptian.ClassEq.classSize_mul_card_centralizer
#print axioms Egyptian.ClassEq.classSize_eq_of_isConj
#print axioms Egyptian.ClassEq.classSize_pos
#print axioms Egyptian.ClassEq.card_centralizer_eq_of_isConj
#print axioms Egyptian.ClassEq.centralizerCard_mk
#print axioms Egyptian.ClassEq.card_filter_mk_eq
#print axioms Egyptian.ClassEq.sum_inv_card_centralizer_filter
#print axioms Egyptian.ClassEq.sum_inv_card_centralizer
#print axioms Egyptian.ClassEq.sum_inv_card_centralizer_reps
#print axioms Egyptian.ClassEq.not_dvd_classSize_iff
#print axioms Egyptian.ClassEq.sum_inv_card_centralizer_not_dvd
-- SylowUnion.lean
#print axioms Egyptian.SylowUnion.mem_centralizer_sylow_iff
#print axioms Egyptian.SylowUnion.not_dvd_classSize_iff
#print axioms Egyptian.SylowUnion.card_filter_mem
#print axioms Egyptian.SylowUnion.Np_eq_card_biUnion
#print axioms Egyptian.SylowUnion.eq_of_normal
#print axioms Egyptian.SylowUnion.Np_eq_card_centralizer_of_normal
#print axioms Egyptian.SylowUnion.Np_dvd_card_of_normal
#print axioms Egyptian.SylowUnion.mem_of_index_dvd_classSize
#print axioms Egyptian.SylowUnion.lemmaF
-- SylowPrime.lean
#print axioms Egyptian.SylowPrime.commute_of_card_prime
#print axioms Egyptian.SylowPrime.le_centralizer_self
#print axioms Egyptian.SylowPrime.eq_zpowers_of_mem_centralizer
#print axioms Egyptian.SylowPrime.eq_of_mem_centralizer_of_dvd_orderOf
#print axioms Egyptian.SylowPrime.p_mul_card_regular_le
#print axioms Egyptian.SylowPrime.relIndex_dvd
#print axioms Egyptian.SylowPrime.mem_centralizer_smul
#print axioms Egyptian.SylowPrime.card_centralizer_sylow_eq
#print axioms Egyptian.SylowPrime.card_eq
#print axioms Egyptian.SylowPrime.card_biUnion_lt
#print axioms Egyptian.SylowPrime.lower_bound
#print axioms Egyptian.SylowPrime.upper_bound
#print axioms Egyptian.SylowPrime.arith_not_dvd
#print axioms Egyptian.SylowPrime.arith_not_dvd'
#print axioms Egyptian.SylowPrime.card_sylow_eq_p
#print axioms Egyptian.SylowPrime.card_sylow_eq_one_of_normal
#print axioms Egyptian.SylowPrime.relIndex_pos
#print axioms Egyptian.SylowPrime.squeeze
#print axioms Egyptian.SylowPrime.normal_iff_Np_dvd
#print axioms Egyptian.SylowPrime.normal_iff_card_dvd
#print axioms Egyptian.SylowPrime.tfae
#print axioms Egyptian.SylowPrime.ratio_of_normal
#print axioms Egyptian.SylowPrime.ratio_bounds
-- TYConverse.lean
#print axioms Egyptian.TYConverse.index_centralizer
#print axioms Egyptian.TYConverse.sq_mem_center
#print axioms Egyptian.TYConverse.commutator_mem_center
#print axioms Egyptian.TYConverse.eq_one_of_odd_orderOf
#print axioms Egyptian.TYConverse.chi_mul
#print axioms Egyptian.TYConverse.chi_sq
#print axioms Egyptian.TYConverse.gauss_sum_sq
#print axioms Egyptian.TYConverse.ty_converse
-- SplitExt.lean
#print axioms Egyptian.SplitExt.conj_inl
#print axioms Egyptian.SplitExt.conj_inr
#print axioms Egyptian.SplitExt.isConj_coset
#print axioms Egyptian.SplitExt.isConj_of_right
#print axioms Egyptian.SplitExt.isConj_inl_iff
#print axioms Egyptian.SplitExt.card_conjClasses
#print axioms Egyptian.SplitExt.card_conjClasses'
#print axioms Egyptian.SplitExt.orbit_one
#print axioms Egyptian.SplitExt.A_pow_three
#print axioms Egyptian.SplitExt.B_pow_three
#print axioms Egyptian.SplitExt.AB_eq
#print axioms Egyptian.SplitExt.AB_sq
#print axioms Egyptian.SplitExt.A_ne_one
#print axioms Egyptian.SplitExt.B_ne_one
#print axioms Egyptian.SplitExt.orderOf_A
#print axioms Egyptian.SplitExt.orderOf_B
#print axioms Egyptian.SplitExt.A_sq
#print axioms Egyptian.SplitExt.B_sq
#print axioms Egyptian.SplitExt.eq_zero_of_three_mul
#print axioms Egyptian.SplitExt.A_fixed
#print axioms Egyptian.SplitExt.A_sq_fixed
#print axioms Egyptian.SplitExt.B_fixed
#print axioms Egyptian.SplitExt.B_sq_fixed
#print axioms Egyptian.SplitExt.three_ne_zero_zmod
#print axioms Egyptian.SplitExt.orderOf_A_zmod
#print axioms Egyptian.SplitExt.orderOf_B_zmod
#print axioms Egyptian.SplitExt.AB_sq_zmod
#print axioms Egyptian.SplitExt.A_fixed_zmod
#print axioms Egyptian.SplitExt.A_sq_fixed_zmod
#print axioms Egyptian.SplitExt.B_fixed_zmod
#print axioms Egyptian.SplitExt.B_sq_fixed_zmod

-- KroneckerSmall.lean
#print axioms Egyptian.KroneckerSmall.brown_SL2Z
#print axioms Egyptian.KroneckerSmall.brown_PSL2Z
#print axioms Egyptian.KroneckerSmall.p6_decomposition
#print axioms Egyptian.KroneckerSmall.class_equation_192
#print axioms Egyptian.KroneckerSmall.class_sizes_192
#print axioms Egyptian.KroneckerSmall.centralizers_192
#print axioms Egyptian.KroneckerSmall.class_equation_192_sizes
-- CrystFinite.lean
#print axioms Egyptian.CrystFinite.inl_conj
#print axioms Egyptian.CrystFinite.mem_ker_delta
#print axioms Egyptian.CrystFinite.inl_conj_comm
#print axioms Egyptian.CrystFinite.conj_by_N_iff
#print axioms Egyptian.CrystFinite.conj_by_N_iff_quotient
#print axioms Egyptian.CrystFinite.card_eq_coker_mul_range
#print axioms Egyptian.CrystFinite.card_eq_range_mul_ker
#print axioms Egyptian.CrystFinite.card_coker_eq_card_ker
#print axioms Egyptian.CrystFinite.card_range_mul_card_ker_zmod
#print axioms Egyptian.CrystFinite.card_coker_eq_card_ker_zmod
#print axioms Egyptian.CrystFinite.card_range_mul_card_ker_semidirect
#print axioms Egyptian.CrystFinite.card_orbits_semidirect
-- SphenicCongruence.lean
#print axioms Egyptian.SphenicCongruence.not_dvd_div_of_squarefree
#print axioms Egyptian.SphenicCongruence.lemma1
#print axioms Egyptian.SphenicCongruence.lemma1_numerator
#print axioms Egyptian.SphenicCongruence.no_prime_divides_exactly_one
#print axioms Egyptian.SphenicCongruence.lagrangian_identity
#print axioms Egyptian.SphenicCongruence.card_ge_of_family_bound
#print axioms Egyptian.SphenicCongruence.card_ge_ceil_of_family_bound
#print axioms Egyptian.SphenicCongruence.mem_relaxedFamily
#print axioms Egyptian.SphenicCongruence.sphenic_lower_bound
-- ItemsTelescoping.lean
#print axioms Egyptian.ItemsTelescoping.squarefree_prod_primes
#print axioms Egyptian.ItemsTelescoping.odd_prod_oddPrimes
#print axioms Egyptian.ItemsTelescoping.mem_oddItems_iff
#print axioms Egyptian.ItemsTelescoping.mem_items_iff
#print axioms Egyptian.ItemsTelescoping.oddItems_subset_items
#print axioms Egyptian.ItemsTelescoping.prod_primes_inj
#print axioms Egyptian.ItemsTelescoping.erase_mem_oddItems
#print axioms Egyptian.ItemsTelescoping.two_mul_mem_items
#print axioms Egyptian.ItemsTelescoping.items_cases
#print axioms Egyptian.ItemsTelescoping.card_firstOddPrimes
#print axioms Egyptian.ItemsTelescoping.firstOddPrimes_spec
#print axioms Egyptian.ItemsTelescoping.O₁_one
#print axioms Egyptian.ItemsTelescoping.O₁_two
#print axioms Egyptian.ItemsTelescoping.O₁_three
#print axioms Egyptian.ItemsTelescoping.swap_step
#print axioms Egyptian.ItemsTelescoping.nmul_mem
#print axioms Egyptian.ItemsTelescoping.exists_swap_of_ne
#print axioms Egyptian.ItemsTelescoping.prod_le_of_firstOddPrimes
#print axioms Egyptian.ItemsTelescoping.telescope_aux
#print axioms Egyptian.ItemsTelescoping.telescoping
#print axioms Egyptian.ItemsTelescoping.prod_le_of_mem_oddItems
#print axioms Egyptian.ItemsTelescoping.prod_mem_oddItems
#print axioms Egyptian.ItemsTelescoping.prod_odd
#print axioms Egyptian.ItemsTelescoping.prod_mem_closure_of_mem
#print axioms Egyptian.ItemsTelescoping.prod_mem_S
#print axioms Egyptian.ItemsTelescoping.multiset_sum_aux
#print axioms Egyptian.ItemsTelescoping.odd_count_aux
#print axioms Egyptian.ItemsTelescoping.telescoping_odd_sum
#print axioms Egyptian.ItemsTelescoping.two_mul_mem_U
#print axioms Egyptian.ItemsTelescoping.U_decomp
#print axioms Egyptian.ItemsTelescoping.not_mem_U_of_not_mem_S
#print axioms Egyptian.ItemsTelescoping.mem_U_of_gt
#print axioms Egyptian.ItemsTelescoping.frobenius_U
#print axioms Egyptian.ItemsTelescoping.frobenius_U_O₁
#print axioms Egyptian.ItemsTelescoping.distinctSums_subset_closure
#print axioms Egyptian.ItemsTelescoping.two_mul_distinct
#print axioms Egyptian.ItemsTelescoping.mem_distinctSums_of_gt
#print axioms Egyptian.ItemsTelescoping.distinct_decomp
#print axioms Egyptian.ItemsTelescoping.finset_sum_eq_multiset
#print axioms Egyptian.ItemsTelescoping.criterion
#print axioms Egyptian.ItemsTelescoping.not_mem_distinctSums_of_not_mem_S
#print axioms Egyptian.ItemsTelescoping.sandwich_exact
#print axioms Egyptian.ItemsTelescoping.sup_mem
#print axioms Egyptian.ItemsTelescoping.firstOddPrimes_erase_sup
#print axioms Egyptian.ItemsTelescoping.B₁_le
#print axioms Egyptian.ItemsTelescoping.B₁_mem
#print axioms Egyptian.ItemsTelescoping.avoid_aux
#print axioms Egyptian.ItemsTelescoping.avoidance
#print axioms Egyptian.ItemsTelescoping.distinctSums_subset_SOne
#print axioms Egyptian.ItemsTelescoping.G_subset_SOne
#print axioms Egyptian.ItemsTelescoping.SOne_subset_S
#print axioms Egyptian.ItemsTelescoping.not_mem_distinctSums_of_not_mem_SOne
#print axioms Egyptian.ItemsTelescoping.exact_of_H
#print axioms Egyptian.ItemsTelescoping.upper_bound_O₁
#print axioms Egyptian.ItemsTelescoping.sandwich_exact_O₁
#print axioms Egyptian.ItemsTelescoping.exact_of_H_O₁
