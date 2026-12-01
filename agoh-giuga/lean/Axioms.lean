import Omega14
import Deriv
import GapDense
import Roughness
import Bijection
import Counting
import Lehmer

/-! Axiom audit for the Giuga-number formalization. Run:
`lake env lean Axioms.lean`. Every theorem should depend only on
`propext`, `Classical.choice` and `Quot.sound`. -/

open MathFormal.AgohGiuga

-- 1. Derivative characterization
#print axioms giuga_cond_iff_deriv
#print axioms giuga_iff_deriv
-- 2. Lemma 1 and gcd(e', e) = 1
#print axioms deriv_coprime
#print axioms deriv_mul
#print axioms rr_mul_deriv_modEq
#print axioms giuga_div_mod
#print axioms giuga_eq_mul_r
-- 3. Lemma 2 (integer form and partial fractions)
#print axioms rr_mul_cofactor_modEq
#print axioms rr_partial_fraction
-- 4. Lemma G
#print axioms gap_lemma
#print axioms gap_lemma_omega
-- 5. Lemma D
#print axioms dense_divisors
#print axioms giuga_dense_divisors
-- 6. Gap roughness
#print axioms gap_roughness
#print axioms gap_roughness_not_dvd
#print axioms least_divisor_rough
-- 7. Bijection lemma
#print axioms bijection_units_sq
-- 8. Counting theorem
#print axioms giuga_sq_dvd_sub
#print axioms card_le_of_dvd_sub
#print axioms sum_inv_sq_Icc_le
#print axioms giuga_count_le
#print axioms giuga_count_le_sqrt
-- reuse of the existing omega >= 14 theorem
#print axioms IsGiuga.odd_card_ge_fourteen
-- 9. Lehmer numbers (lehmer.md)
-- 9a. basic facts
#print axioms IsLehmer.coprime_totient
#print axioms IsLehmer.squarefree
#print axioms IsLehmer.odd
#print axioms IsLehmer.not_dvd_sub_one
#print axioms IsLehmer.coprime_totient_of_dvd
-- 9b. r_L and Lemma 1_L
#print axioms rL_spec
#print axioms rL_lt
#print axioms eq_rL_of_modEq
#print axioms IsLehmer.mul_div_modEq
#print axioms IsLehmer.div_modEq_rL
#print axioms IsLehmer.div_eq_rL
#print axioms IsLehmer.eq_mul_rL
-- 9c. Lemma 2
#print axioms lemma2_identity
#print axioms lemma2_dvd_iff
#print axioms totient_mul_prime
#print axioms lemma2_totient_dvd_iff
#print axioms IsLehmer.exists_j
-- 9d. residues of j
#print axioms lemma2_j_modEq_f
#print axioms lemma2_j_modEq_m
#print axioms lemma2_j_unique
#print axioms IsLehmer.j_unique
-- 9e. Lemma G_L and dense divisors
#print axioms prod_one_add_mul_one_sub_sum_le
#print axioms mul_le_succ_mul_totient
#print axioms IsLehmer.gap_lemma
#print axioms IsLehmer.gap_lemma_two_mul
#print axioms IsLehmer.largest_prime_sq_le
#print axioms IsLehmer.dense_divisors
#print axioms IsLehmer.dense_divisors_div_max

-- ω ≥ 14 for odd Giuga numbers (ModFour, GiugaEq, Omega14)
#print axioms card_mod_four
#print axioms giuga_eq
#print axioms odd_giuga_card_mod_four
#print axioms search_sound
#print axioms search_excludes
#print axioms card_ge_fourteen
#print axioms odd_giuga_omega_ge_fourteen
