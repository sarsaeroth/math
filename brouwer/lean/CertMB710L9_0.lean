import CertMB710T
import CertMB710W
import Mathlib.Tactic.IntervalCases

set_option Elab.async false
set_option maxHeartbeats 0

namespace Simplicial.Cert.CertMB710

open Simplicial.Cert

theorem lv9_0 : all2 (fun Y ws => extOKM 42 T9 Y ws) (T8.sub 4 0).toL (W9 0) = true := by
  decide +kernel

theorem lv9_1 : all2 (fun Y ws => extOKM 42 T9 Y ws) (T8.sub 4 1).toL (W9 1) = true := by
  decide +kernel

theorem lv9_2 : all2 (fun Y ws => extOKM 42 T9 Y ws) (T8.sub 4 2).toL (W9 2) = true := by
  decide +kernel

theorem lv9_3 : all2 (fun Y ws => extOKM 42 T9 Y ws) (T8.sub 4 3).toL (W9 3) = true := by
  decide +kernel

theorem lv9_4 : all2 (fun Y ws => extOKM 42 T9 Y ws) (T8.sub 4 4).toL (W9 4) = true := by
  decide +kernel

theorem lv9_5 : all2 (fun Y ws => extOKM 42 T9 Y ws) (T8.sub 4 5).toL (W9 5) = true := by
  decide +kernel

theorem lv9_6 : all2 (fun Y ws => extOKM 42 T9 Y ws) (T8.sub 4 6).toL (W9 6) = true := by
  decide +kernel

theorem lv9_7 : all2 (fun Y ws => extOKM 42 T9 Y ws) (T8.sub 4 7).toL (W9 7) = true := by
  decide +kernel

theorem lv9_8 : all2 (fun Y ws => extOKM 42 T9 Y ws) (T8.sub 4 8).toL (W9 8) = true := by
  decide +kernel

theorem lv9_9 : all2 (fun Y ws => extOKM 42 T9 Y ws) (T8.sub 4 9).toL (W9 9) = true := by
  decide +kernel

theorem lv9_10 : all2 (fun Y ws => extOKM 42 T9 Y ws) (T8.sub 4 10).toL (W9 10) = true := by
  decide +kernel

theorem lv9_11 : all2 (fun Y ws => extOKM 42 T9 Y ws) (T8.sub 4 11).toL (W9 11) = true := by
  decide +kernel

theorem lv9_12 : all2 (fun Y ws => extOKM 42 T9 Y ws) (T8.sub 4 12).toL (W9 12) = true := by
  decide +kernel

theorem lv9_13 : all2 (fun Y ws => extOKM 42 T9 Y ws) (T8.sub 4 13).toL (W9 13) = true := by
  decide +kernel

theorem lv9_14 : all2 (fun Y ws => extOKM 42 T9 Y ws) (T8.sub 4 14).toL (W9 14) = true := by
  decide +kernel

theorem lv9_15 : all2 (fun Y ws => extOKM 42 T9 Y ws) (T8.sub 4 15).toL (W9 15) = true := by
  decide +kernel

theorem lvp9_0 : ∀ c, 0 ≤ c → c < 16 → all2 (fun Y ws => extOKM 42 T9 Y ws) (T8.sub 4 c).toL (W9 c) = true := by
  intro c h1 h2
  interval_cases c
  exacts [lv9_0, lv9_1, lv9_2, lv9_3, lv9_4, lv9_5, lv9_6, lv9_7, lv9_8, lv9_9, lv9_10, lv9_11, lv9_12, lv9_13, lv9_14, lv9_15]

end Simplicial.Cert.CertMB710
