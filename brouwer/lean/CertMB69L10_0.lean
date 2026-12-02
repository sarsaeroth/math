import CertMB69T
import CertMB69W
import Mathlib.Tactic.IntervalCases

set_option Elab.async false
set_option maxHeartbeats 0

namespace Simplicial.Cert.CertMB69

open Simplicial.Cert

theorem lv10_0 : all2 (fun Y ws => extOKM 54 T10 Y ws) (T9.sub 4 0).toL (W10 0) = true := by
  decide +kernel

theorem lv10_1 : all2 (fun Y ws => extOKM 54 T10 Y ws) (T9.sub 4 1).toL (W10 1) = true := by
  decide +kernel

theorem lv10_2 : all2 (fun Y ws => extOKM 54 T10 Y ws) (T9.sub 4 2).toL (W10 2) = true := by
  decide +kernel

theorem lv10_3 : all2 (fun Y ws => extOKM 54 T10 Y ws) (T9.sub 4 3).toL (W10 3) = true := by
  decide +kernel

theorem lv10_4 : all2 (fun Y ws => extOKM 54 T10 Y ws) (T9.sub 4 4).toL (W10 4) = true := by
  decide +kernel

theorem lv10_5 : all2 (fun Y ws => extOKM 54 T10 Y ws) (T9.sub 4 5).toL (W10 5) = true := by
  decide +kernel

theorem lv10_6 : all2 (fun Y ws => extOKM 54 T10 Y ws) (T9.sub 4 6).toL (W10 6) = true := by
  decide +kernel

theorem lv10_7 : all2 (fun Y ws => extOKM 54 T10 Y ws) (T9.sub 4 7).toL (W10 7) = true := by
  decide +kernel

theorem lv10_8 : all2 (fun Y ws => extOKM 54 T10 Y ws) (T9.sub 4 8).toL (W10 8) = true := by
  decide +kernel

theorem lv10_9 : all2 (fun Y ws => extOKM 54 T10 Y ws) (T9.sub 4 9).toL (W10 9) = true := by
  decide +kernel

theorem lv10_10 : all2 (fun Y ws => extOKM 54 T10 Y ws) (T9.sub 4 10).toL (W10 10) = true := by
  decide +kernel

theorem lv10_11 : all2 (fun Y ws => extOKM 54 T10 Y ws) (T9.sub 4 11).toL (W10 11) = true := by
  decide +kernel

theorem lv10_12 : all2 (fun Y ws => extOKM 54 T10 Y ws) (T9.sub 4 12).toL (W10 12) = true := by
  decide +kernel

theorem lv10_13 : all2 (fun Y ws => extOKM 54 T10 Y ws) (T9.sub 4 13).toL (W10 13) = true := by
  decide +kernel

theorem lv10_14 : all2 (fun Y ws => extOKM 54 T10 Y ws) (T9.sub 4 14).toL (W10 14) = true := by
  decide +kernel

theorem lv10_15 : all2 (fun Y ws => extOKM 54 T10 Y ws) (T9.sub 4 15).toL (W10 15) = true := by
  decide +kernel

theorem lvp10_0 : ∀ c, 0 ≤ c → c < 16 → all2 (fun Y ws => extOKM 54 T10 Y ws) (T9.sub 4 c).toL (W10 c) = true := by
  intro c h1 h2
  interval_cases c
  exacts [lv10_0, lv10_1, lv10_2, lv10_3, lv10_4, lv10_5, lv10_6, lv10_7, lv10_8, lv10_9, lv10_10, lv10_11, lv10_12, lv10_13, lv10_14, lv10_15]

end Simplicial.Cert.CertMB69
