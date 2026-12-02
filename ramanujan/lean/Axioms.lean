import Andrews
import B3T1
import B3T1N1
import B3T1N2
import B3T1N3
import Bailey
import BaileyLemmas
import BasePairs
import C3T1
import C3T1A1
import C3T1A3
import C3T1B2
import Congruence5
import Congruence7
import Durfee
import DurfeeC
import Euler
import F0
import F0C
import F0C2
import F0C3
import F0C4
import FiniteJacobi
import Gauss
import Jacobi
import NahmB3A1
import NahmC3A1
import NahmF2
import PairP1
import PairP2
import PairP3
import QCV
import TadpoleB3
import TripleProduct
import UVC
import WChain

/-! Axiom check for every main theorem. Run: `lake env lean Axioms.lean`.
Each should report only `propext`, `Classical.choice`, `Quot.sound`. -/

-- Earlier results: congruences, Jacobi's identity, Theorem A (C3,A1)
#print axioms Ramanujan.ramanujan_congr_five
#print axioms Ramanujan.ramanujan_congr_seven
#print axioms Ramanujan.pentagonalSeries_pow_three
#print axioms Ramanujan.WithPiTopology.hasProd_one_sub_X_pow_pow_three
#print axioms Ramanujan.QSeries.euler
#print axioms Ramanujan.QSeries.nahm_C3A1
#print axioms Ramanujan.QSeries.nahm_C3A1_cleared

open Ramanujan.QSeries
-- Andrews' sums with an arbitrary parameter
#print axioms andrewsBailey
#print axioms andrewsBailey_mul
#print axioms andrewsGauss
#print axioms andrewsGauss_mul
-- Theorem 2, (B3,A1)
#print axioms nahm_B3A1
#print axioms nahm_B3A1_ip
#print axioms nahmB_reduction
#print axioms evenB_sum_mul
#print axioms oddB_sum_mul
-- F2 cases
#print axioms shiftedEulerM
#print axioms nahm_C3A1_F2
#print axioms nahm_C3A1_F2_ip
#print axioms evenC_sum_mul
#print axioms oddC_sum_mul
#print axioms nahm_B3A1_F2
#print axioms nahm_B3A1_F2_ip
#print axioms evenD_sum
#print axioms oddD_sum
-- Bailey machinery
#print axioms cauchy
#print axioms durfee
#print axioms finiteCauchy
#print axioms bailey_lemma
#print axioms baileyPair_chain
#print axioms baileyPair_shift
-- Jacobi triple product
#print axioms eulerEps
#print axioms jacobiTripleProduct
#print axioms theta9_four
#print axioms gauss_phi
-- Round 2: base pairs, lemmas, tadpole (B3,T1) Bailey sums
#print axioms sixPhiFive_one
#print axioms sixPhiFive_t
#print axioms pairP1
#print axioms pairP2
#print axioms pairP3
#print axioms baileyPair_B
#print axioms baileyPairTw_C
#print axioms baileyPairTw_chain
#print axioms sum_alphaP2_theta
#print axioms b3t1_doubleSum
#print axioms b3t1_W22_doubleSum
#print axioms b3t1_W02_doubleSum
-- Round 3: (B3,T1) B = 0 end to end
#print axioms qChuVandermonde
#print axioms W00_product
#print axioms durfee_general
#print axioms f0_durfee
#print axioms two_theta
#print axioms b3t1_B0_ip
#print axioms b3t1_B0
-- Round 4: (C3,T1) B = 0 end to end
#print axioms durfeeC_general
#print axioms f0C3_durfee
#print axioms U_product
#print axioms V_product
#print axioms psiS_product
#print axioms c3t1_B0_ip
#print axioms c3t1_B0_phiPsi
#print axioms c3t1_B0
-- Round 4: (B3,T1) companions N1 = f_(0,0,1), N2 = f_(2,-2,1)
#print axioms even_assembly
#print axioms f1_durfee
#print axioms W22_product
#print axioms b3t1_N1_ip
#print axioms b3t1_N1
#print axioms two_theta2
#print axioms f2_durfee
#print axioms W02_product
#print axioms odd_assembly
#print axioms b3t1_N2_ip
#print axioms b3t1_N2
-- Round 4: (C3,T1) B = (-1,1,0) end to end
#print axioms f0D_durfee
#print axioms sum_alphaP1s_theta
#print axioms U2_product
#print axioms sum_alphaP2_negX
#print axioms V2_product
#print axioms c3t1_B2_ip
#print axioms c3t1_B2
-- Round 5: (C3,T1) B = (1,-1,2) end to end
#print axioms f0E_durfee
#print axioms sum_alphaP1s_even
#print axioms sum_gamU_theta
#print axioms U3_product
#print axioms sum_gamV_theta
#print axioms V3_product
#print axioms c3t1_a1_ip
#print axioms c3t1_a1
-- Round 5: (C3,T1) B = (0,-1,2), two-term form
#print axioms f0F_durfee
#print axioms sum_alphaC_theta
#print axioms U4_product
#print axioms cTil_gamV
#print axioms sum_deltaC_theta
#print axioms V4_product
#print axioms c3t1_a3_ip
#print axioms c3t1_a3
-- Round 5: (B3,T1) fourth function N3 = f_(-2,2,-1) - f_(2,-2,1)
#print axioms fWM_succ
#print axioms tsum_fWM
#print axioms sum_deltaCX_theta
#print axioms tsum_fW3
#print axioms W0m2_product
#print axioms pF3_durfee
#print axioms f3_durfee
#print axioms b3t1_N3m_ip
#print axioms b3t1_N3m
#print axioms b3t1_N3
