import Defs
import ColourOrder
import GoodBasics
import FourCycle
import SunLemma
import Circulation
import Example
import CycleBound
import ParityCert
import FanSun
import Prop5
import OreK4
import QuasiEdge
import HavelH1
import Patch
import Moser
import FaceExtension
import ApexExtension
import TriangleSharing
import LemmaF
import LemmaFDiamond
import LemmaFQuasi
import LemmaFTip
import LemmaFK4Defs
import LemmaFK4
import HeightH

/-! Axiom check. Run: `lake env lean Axioms.lean`.
Every line should report `[propext, Classical.choice, Quot.sound]` or a subset.
Covers every main theorem of the library (all `roots` in `lakefile.toml`). -/

open WRPlanar

#print axioms colourOrder_semiTransitive
#print axioms isSemiTransitivelyOrientable_of_goodColouring
#print axioms walkCirc_inducedFourCycle
#print axioms walkCirc_threeSun
#print axioms chainCirc_walkChain
#print axioms not_semiTransitivelyOrientable_of_sun_combination
#print axioms sunQuad_not_semiTransitivelyOrientable
-- 2026-11-30: Lemmas B, C, D, Moser, face extension, Lemma G core
#print axioms isK4Free_iff_cliqueFree
#print axioms isGood_iff_noRainbow
#print axioms IsGoodColouring.mono
#print axioms isGood_of_avoids
#print axioms noRainbow_iff_cycPat
#print axioms oreK4_lemmaB
#print axioms quasiEdge_cycle_old
#print axioms quasiEdge_lemmaC
#print axioms quasiEdge_lemmaC'
#print axioms h0Colour_proper
#print axioms tw1K4_good
#print axioms havelH1_good
#print axioms havelH1_semiTransitive
#print axioms patch_lemmaD
#print axioms moser_tame
#print axioms moser_thm2
#print axioms moser_K4Free
#print axioms cycle_common_nbr
#print axioms faceExtension_good
#print axioms faceExtension_K4Free
#print axioms semiTransitive_of_faceExtension
#print axioms semiTransitive_of_threeColouring
#print axioms sun_hasClaw
#print axioms not_hasClaw_of_matching
#print axioms not_hasClaw_of_isolated
#print axioms sharing_mono_of_fresh
#print axioms patch_not_hasClaw
#print axioms isolated_of_fresh
#print axioms diamond_step
-- 2026-11-30, third pass: Proposition 5, Lemma D′, apex extension, Lemma F local lemmas
#print axioms walkCirc_sunHex
#print axioms IsThreeSun.toSunHex
#print axioms not_semiTransitivelyOrientable_of_sunHex_combination
#print axioms edge_in_two_triangles
#print axioms atMostOneExtra_of_encard
#print axioms IsSunFrame.toSunHex
#print axioms inducedFourCycle_of_atMostOne
#print axioms prop5_not_semiTransitivelyOrientable
#print axioms patch_lemmaD'
#print axioms CycPat.opp
#print axioms apex_cycle
#print axioms apexExtension_good
#print axioms semiTransitive_of_apexExtension
#print axioms apexExtension_K4Free
#print axioms LemmaF.faceTame_iff_card
#print axioms LemmaF.baseGoal_of_cover
#print axioms LemmaF.lemmaF_diamond
#print axioms LemmaF.lemmaF_quasiEdge
#print axioms LemmaF.lemmaF_tip
#print axioms LemmaF.modelT_adj_iff
#print axioms LemmaF.modelH_adj_iff
#print axioms LemmaF.postModel_adj_iff
#print axioms LemmaF.admT_count
#print axioms LemmaF.admH_count
#print axioms LemmaF.validChord_count
#print axioms LemmaF.postModel_faces
#print axioms LemmaF.modelT_deg3
#print axioms LemmaF.tipCfg_complete
-- 2026-12-01, fourth pass: Lemma 1.1, Theorem A, 3-sun, odd wheels, Theorem G(i)
#print axioms walkCirc_parity
#print axioms abs_walkCirc_le
#print axioms abs_walkCirc_le_nonclique
#print axioms walkCirc_fourCycle
#print axioms IsSemiTransitive.flip
#print axioms walkCirc_flip
#print axioms not_semiTransitivelyOrientable_of_zsmul
#print axioms not_semiTransitivelyOrientable_of_parity
#print axioms walkChain_diamonds
#print axioms not_semiTransitivelyOrientable_of_threeSun_chain
#print axioms not_semiTransitivelyOrientable_of_sunHex_nonClique
#print axioms wheel_not_semiTransitivelyOrientable
#print axioms fanSun_algebra
#print axioms fanSun_not_semiTransitivelyOrientable
#print axioms fanSunGraph_not_semiTransitivelyOrientable
-- Lemma F on the K4-based graphs (LemmaFK4Defs, LemmaFK4)
#print axioms LemmaFK4.good_withChord
#print axioms LemmaFK4.goodCheck_iff
#print axioms LemmaFK4.goal_of_cover
#print axioms LemmaFK4.tw1G_adj_iff
#print axioms LemmaFK4.h1G_adj_iff
#print axioms LemmaFK4.tw1G_iso
#print axioms LemmaFK4.h1G_iso
#print axioms LemmaFK4.lemmaF_tw1K4
#print axioms LemmaFK4.lemmaF_havelH1
-- Theorem H (HeightH)
#print axioms nodup_of_isChain
#print axioms exists_run
#print axioms exists_path_of_tight
#print axioms heightH_algebra
#print axioms heightH_outer_tight
#print axioms heightH_path
#print axioms heightGraph_eq_fanSun_minus_r0
#print axioms heightGraph_path
