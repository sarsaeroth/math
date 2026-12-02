import ConjC
import GraphEqExtra
import GraphEqSplit
import LewH
import PaleyUpper
import Paley
import ApproxAsymp
import LewExtra
import RankSharp
import ShiftRank
import CertBridge

/-! Axiom check for the main theorems. Run: `lake env lean Axioms.lean`.
Each should report exactly `propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms Brouwer.Split.theoremA
#print axioms Brouwer.brouwer
#print axioms Brouwer.Weighted.weighted_gmb'
#print axioms Brouwer.Weighted.groneMerris
#print axioms Brouwer.Weighted.gmbSplit
#print axioms Brouwer.Weighted.weighted_brouwer
#print axioms Brouwer.Weighted.weighted_brouwer_any_topSum
#print axioms Brouwer.Weighted.weighted_brouwer_any_eq_clique
#print axioms Brouwer.Weighted.deficit_ge
#print axioms Brouwer.Weighted.isChain_iff_threshold
#print axioms Brouwer.Weighted.threshold_spectrum
#print axioms Brouwer.Weighted.chain_proj_eq_spec
#print axioms Brouwer.Weighted.weighted_brouwer_eq_iff_threshold
#print axioms Brouwer.Split.eqmain_eig
#print axioms Brouwer.LewH.not_lewConj
#print axioms Brouwer.LewH.lew_P4
#print axioms Brouwer.ConjC.conjC_false
#print axioms Brouwer.Paley.lemma_reg
#print axioms Brouwer.Paley.blowup_bound_eig
#print axioms Brouwer.Paley.paley_multiplicity
#print axioms Brouwer.Paley.infinite_k43
#print axioms Brouwer.Paley.prop44
#print axioms Simplicial.degree_split_bound
#print axioms Simplicial.abebe
#print axioms Simplicial.Cascade.KK_eq
#print axioms Simplicial.Cascade.KK_low
#print axioms Simplicial.shiftrank_card
#print axioms Simplicial.ShiftRank.shiftRank_mono
#print axioms Simplicial.rank_bound_general
#print axioms Simplicial.rankBound_sharp
#print axioms Simplicial.duvalReiner_le
#print axioms Simplicial.conjB_shifted_g
#print axioms Simplicial.B_le_k
#print axioms Simplicial.B_of_card_le
#print axioms Simplicial.B_cone
#print axioms Simplicial.B_union
#print axioms Simplicial.B_of_rank_le_uncond
#print axioms Simplicial.B_sparse
#print axioms Simplicial.B_pseudomanifold
#print axioms Simplicial.complement_duality
#print axioms Simplicial.ell_eq
#print axioms Simplicial.ell_le
#print axioms Simplicial.lew_of_conjB
#print axioms Simplicial.lew_shifted
#print axioms Simplicial.lew_oriented_le4
#print axioms Simplicial.lew_oriented_k_le8
#print axioms Simplicial.lew_degree_sum
#print axioms Simplicial.approxB_KK
#print axioms Simplicial.approxB_asymptotic
#print axioms Simplicial.B_table_analytic
#print axioms Simplicial.B_table_full
#print axioms Simplicial.lew_dim2_full
#print axioms Simplicial.lew_dim3_full
