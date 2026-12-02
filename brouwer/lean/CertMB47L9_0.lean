import CertMB47T
import CertMB47W
import Mathlib.Tactic.IntervalCases

set_option Elab.async false
set_option maxHeartbeats 0

namespace Simplicial.Cert.CertMB47

open Simplicial.Cert

theorem lv9_0 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 0).toL (W9 0) = true := by
  decide +kernel

theorem lv9_1 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 1).toL (W9 1) = true := by
  decide +kernel

theorem lv9_2 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 2).toL (W9 2) = true := by
  decide +kernel

theorem lv9_3 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 3).toL (W9 3) = true := by
  decide +kernel

theorem lv9_4 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 4).toL (W9 4) = true := by
  decide +kernel

theorem lv9_5 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 5).toL (W9 5) = true := by
  decide +kernel

theorem lv9_6 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 6).toL (W9 6) = true := by
  decide +kernel

theorem lv9_7 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 7).toL (W9 7) = true := by
  decide +kernel

theorem lv9_8 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 8).toL (W9 8) = true := by
  decide +kernel

theorem lv9_9 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 9).toL (W9 9) = true := by
  decide +kernel

theorem lv9_10 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 10).toL (W9 10) = true := by
  decide +kernel

theorem lv9_11 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 11).toL (W9 11) = true := by
  decide +kernel

theorem lv9_12 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 12).toL (W9 12) = true := by
  decide +kernel

theorem lv9_13 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 13).toL (W9 13) = true := by
  decide +kernel

theorem lv9_14 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 14).toL (W9 14) = true := by
  decide +kernel

theorem lv9_15 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 15).toL (W9 15) = true := by
  decide +kernel

theorem lv9_16 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 16).toL (W9 16) = true := by
  decide +kernel

theorem lv9_17 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 17).toL (W9 17) = true := by
  decide +kernel

theorem lv9_18 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 18).toL (W9 18) = true := by
  decide +kernel

theorem lv9_19 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 19).toL (W9 19) = true := by
  decide +kernel

theorem lv9_20 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 20).toL (W9 20) = true := by
  decide +kernel

theorem lv9_21 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 21).toL (W9 21) = true := by
  decide +kernel

theorem lv9_22 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 22).toL (W9 22) = true := by
  decide +kernel

theorem lv9_23 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 23).toL (W9 23) = true := by
  decide +kernel

theorem lv9_24 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 24).toL (W9 24) = true := by
  decide +kernel

theorem lv9_25 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 25).toL (W9 25) = true := by
  decide +kernel

theorem lv9_26 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 26).toL (W9 26) = true := by
  decide +kernel

theorem lv9_27 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 27).toL (W9 27) = true := by
  decide +kernel

theorem lv9_28 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 28).toL (W9 28) = true := by
  decide +kernel

theorem lv9_29 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 29).toL (W9 29) = true := by
  decide +kernel

theorem lv9_30 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 30).toL (W9 30) = true := by
  decide +kernel

theorem lv9_31 : all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 31).toL (W9 31) = true := by
  decide +kernel

theorem lvp9_0 : ∀ c, 0 ≤ c → c < 32 → all2 (fun Y ws => extOKM 40 T9 Y ws) (T8.sub 5 c).toL (W9 c) = true := by
  intro c h1 h2
  interval_cases c
  exacts [lv9_0, lv9_1, lv9_2, lv9_3, lv9_4, lv9_5, lv9_6, lv9_7, lv9_8, lv9_9, lv9_10, lv9_11, lv9_12, lv9_13, lv9_14, lv9_15, lv9_16, lv9_17, lv9_18, lv9_19, lv9_20, lv9_21, lv9_22, lv9_23, lv9_24, lv9_25, lv9_26, lv9_27, lv9_28, lv9_29, lv9_30, lv9_31]

end Simplicial.Cert.CertMB47
