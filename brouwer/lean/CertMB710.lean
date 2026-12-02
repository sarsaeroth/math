import CertMB710L2_0
import CertMB710L3_0
import CertMB710L4_0
import CertMB710L5_0
import CertMB710L6_0
import CertMB710L7_0
import CertMB710L7_1
import CertMB710L8_0
import CertMB710L8_1
import CertMB710L8_2
import CertMB710L8_3
import CertMB710L9_0
import CertMB710L10_0
import CertMB710L11_0
import CertMB710L12_0
import CertCompleteB

set_option Elab.async false
set_option maxHeartbeats 0

namespace Simplicial.Cert.CertMB710

open Simplicial.Cert

theorem val1 : validM 1 T1 = true := by decide +kernel

theorem val2 : validM 2 T2 = true := by decide +kernel

theorem val3 : validM 3 T3 = true := by decide +kernel

theorem val4 : validM 4 T4 = true := by decide +kernel

theorem val5 : validM 5 T5 = true := by decide +kernel

theorem val6 : validM 6 T6 = true := by decide +kernel

theorem val7 : validM 7 T7 = true := by decide +kernel

theorem val8 : validM 8 T8 = true := by decide +kernel

theorem val9 : validM 9 T9 = true := by decide +kernel

theorem val10 : validM 10 T10 = true := by decide +kernel

theorem val11 : validM 11 T11 = true := by decide +kernel

theorem val12 : validM 12 T12 = true := by decide +kernel

theorem level2 : LevelOKM 0 T1 T2 :=
  levelOKM_of_sub 0 W2 (fun c hc => by
    exact lvp2_0 c (by omega) (by omega)
  )

theorem level3 : LevelOKM 0 T2 T3 :=
  levelOKM_of_sub 0 W3 (fun c hc => by
    exact lvp3_0 c (by omega) (by omega)
  )

theorem level4 : LevelOKM 0 T3 T4 :=
  levelOKM_of_sub 0 W4 (fun c hc => by
    exact lvp4_0 c (by omega) (by omega)
  )

theorem level5 : LevelOKM 0 T4 T5 :=
  levelOKM_of_sub 0 W5 (fun c hc => by
    exact lvp5_0 c (by omega) (by omega)
  )

theorem level6 : LevelOKM 0 T5 T6 :=
  levelOKM_of_sub 3 W6 (fun c hc => by
    exact lvp6_0 c (by omega) (by omega)
  )

theorem level7 : LevelOKM 12 T6 T7 :=
  levelOKM_of_sub 7 W7 (fun c hc => by
    rcases Nat.lt_or_ge c 64 with h0 | h0
    · exact lvp7_0 c (by omega) h0
    exact lvp7_1 c (by omega) (by omega)
  )

theorem level8 : LevelOKM 26 T7 T8 :=
  levelOKM_of_sub 8 W8 (fun c hc => by
    rcases Nat.lt_or_ge c 64 with h0 | h0
    · exact lvp8_0 c (by omega) h0
    rcases Nat.lt_or_ge c 128 with h1 | h1
    · exact lvp8_1 c (by omega) h1
    rcases Nat.lt_or_ge c 192 with h2 | h2
    · exact lvp8_2 c (by omega) h2
    exact lvp8_3 c (by omega) (by omega)
  )

theorem level9 : LevelOKM 42 T8 T9 :=
  levelOKM_of_sub 4 W9 (fun c hc => by
    exact lvp9_0 c (by omega) (by omega)
  )

theorem level10 : LevelOKM 60 T9 T10 :=
  levelOKM_of_sub 2 W10 (fun c hc => by
    exact lvp10_0 c (by omega) (by omega)
  )

theorem level11 : LevelOKM 80 T10 T11 :=
  levelOKM_of_sub 1 W11 (fun c hc => by
    exact lvp11_0 c (by omega) (by omega)
  )

theorem level12 : LevelOKM 102 T11 T12 :=
  levelOKM_of_sub 0 W12 (fun c hc => by
    exact lvp12_0 c (by omega) (by omega)
  )

def C12_0 : List SCert := [⟨10000000000,57708333333,[(123438,[289,289,289,289,289,289,289,289,289,289,289,289]),(3438,[(-35),120,(-70),(-82),(-400),(-357),246,549,44,(-249),457,(-223)]),(3438,[236,(-688),(-524),(-84),211,180,123,206,206,5,109,21]),(3438,[0,148,(-6),149,401,13,(-1),(-157),276,(-831),40,(-34)]),(3438,[0,(-108),(-20),(-16),(-376),(-85),(-23),(-44),16,(-228),(-1),886]),(3438,[112,144,(-58),(-29),112,(-248),(-52),537,181,(-8),(-749),59]),(3438,[848,67,165,(-399),(-40),(-118),(-147),(-137),(-137),(-97),51,(-57)]),(3438,[0,(-11),61,(-23),61,454,284,281,(-730),(-273),(-136),33]),(3438,[(-253),96,(-24),(-404),492,(-121),(-490),276,(-185),73,316,225]),(3437,[217,(-179),1,734,(-13),(-192),(-480),153,(-281),(-25),103,(-38)]),(3437,[7,(-119),16,88,386,(-644),514,(-205),(-282),110,3,126]),(3437,[(-132),(-560),776,(-101),11,(-39),(-22),138,138,(-98),(-39),(-72)])],[]⟩,
  ⟨10000000000,57631527043,[(113644,[(-30),301,301,301,301,301,301,301,301,301,301,304]),(19248,[(-854),(-58),(-58),(-58),(-58),(-58),(-58),(-58),(-58),(-58),(-58),487]),(3553,[0,199,550,(-152),(-648),(-359),(-103),48,181,142,142,0]),(3553,[0,(-136),(-13),571,124,(-236),(-705),92,(-79),191,191,0]),(3553,[0,7,360,(-561),415,147,(-475),313,57,(-131),(-131),0]),(3553,[0,(-7),1,(-7),3,0,1,(-6),(-4),717,(-697),0]),(3553,[0,(-706),(-126),(-11),(-289),242,10,364,457,29,29,0]),(3553,[0,359,(-61),364,(-157),9,(-64),345,236,(-502),(-528),0]),(3553,[0,(-420),669,319,92,104,178,(-242),(-236),(-232),(-232),0]),(3553,[0,(-138),4,(-25),414,(-662),178,(-176),546,(-71),(-71),0]),(3553,[0,(-136),(-12),(-28),65,(-432),315,671,(-489),23,23,0])],[(2234,[519,(-77),(-77),(-77),(-77),(-77),(-77),(-77),(-77),(-77),(-77),819])]⟩,
  ⟨10000000000,57727272727,[(113409,[0,(-302),(-302),(-302),(-302),(-302),(-302),(-302),(-302),(-302),(-302),(-302)]),(23409,[(-816),0,0,0,0,0,0,0,0,0,(-408),408]),(3409,[0,(-142),(-754),(-140),548,162,125,174,112,(-81),(-2),(-2)]),(3409,[0,96,182,(-273),226,(-298),(-658),404,372,(-86),18,18]),(3409,[0,(-363),(-50),(-420),(-136),(-208),45,30,(-199),319,491,491]),(3409,[0,125,(-271),62,(-164),185,(-364),(-46),3,809,(-169),(-169)]),(3409,[0,155,(-7),(-76),40,(-654),483,333,(-62),273,(-242),(-242)]),(3409,[0,(-610),17,97,(-414),180,143,398,449,(-1),(-130),(-130)]),(3409,[0,(-280),467,(-479),412,321,109,(-90),(-144),186,(-251),(-251)]),(3409,[0,(-507),113,613,406,(-311),(-194),(-123),(-151),133,10,10]),(3409,[0,24,11,120,(-67),237,(-149),648,(-685),(-111),(-14),(-14)])],[(6590,[(-577),0,0,0,0,0,0,0,0,0,577,(-577)])]⟩]

def C12 : List (List SCert) := [C12_0]

theorem ce12_0 : all2 (fun Z c => validFam 7 (Z.map (bitsTo 32)) && certOK 10 ((fun f : ℕ => (6 : ℤ) * f + 11) Z.length) (Z.map (bitsTo 32)) c) ((T12.sub 0 0).toL.filter (fun Z => Nat.ble 102 (e2M Z))) (C12.getD 0 []) = true := by
  decide +kernel

theorem certs12 : CertsOKM 7 10 102 (fun f : ℕ => (6 : ℤ) * f + 11) T12 :=
  certsOKM_of_sub 0 C12 (fun c hc => by
    interval_cases c
    exacts [ce12_0])

def T : ℕ → BM
  | 1 => T1
  | 2 => T2
  | 3 => T3
  | 4 => T4
  | 5 => T5
  | 6 => T6
  | 7 => T7
  | 8 => T8
  | 9 => T9
  | 10 => T10
  | 11 => T11
  | 12 => T12
  | _ => .em

def thr2 : ℕ → ℕ
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 12
  | 8 => 26
  | 9 => 42
  | 10 => 60
  | 11 => 80
  | 12 => 102
  | _ => 0

theorem h1 : (T 1).toL = [[2 ^ 7 - 1]] := by decide +kernel

theorem hval : ∀ f, 1 ≤ f → f ≤ 12 → validM f (T f) = true := by
  intro f h1 h2
  interval_cases f
  exacts [val1, val2, val3, val4, val5, val6, val7, val8, val9, val10, val11, val12]

theorem hlev : ∀ f, 2 ≤ f → f ≤ 12 → LevelOKM (thr2 f) (T (f - 1)) (T f) := by
  intro f h1 h2
  interval_cases f
  exacts [level2, level3, level4, level5, level6, level7, level8, level9, level10, level11, level12]

theorem hthr : ∀ f, 2 ≤ f → f ≤ 12 → thr2 (f - 1) = 0 ∨ thr2 (f - 1) + 2 * (f - 1) ≤ thr2 f := by
  intro f h1 h2
  interval_cases f <;> decide

end Simplicial.Cert.CertMB710

namespace Simplicial.Cert

open Finset

theorem certM_B710 {V : Type*} [Fintype V] [LinearOrder V] (X : Finset (Finset V))
    (hX : RC 7 X) (h : (#X = 12 ∧ 102 ≤ E2s X)) (ht : 10 ≤ Fintype.card (Finset V)) :
    ∑ i : Fin 10, (laplacian_isHermitian X).eigenvalues₀ (Fin.castLE ht i) ≤ (6 : ℝ) * #X + 11 := by
  rcases h with ⟨hc, he⟩
  · have := case_boundM 7 10 12 CertMB710.T CertMB710.thr2 CertMB710.h1 CertMB710.hval CertMB710.hlev
      CertMB710.hthr 12 102 (by norm_num) (by norm_num) (by decide) _ CertMB710.certs12 X hX hc he ht
    rw [hc]; push_cast at this ⊢; linarith

end Simplicial.Cert

#print axioms Simplicial.Cert.certM_B710
