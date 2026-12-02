import CertMB710T
import CertMB710W
import Mathlib.Tactic.IntervalCases

set_option Elab.async false
set_option maxHeartbeats 0

namespace Simplicial.Cert.CertMB710

open Simplicial.Cert

theorem lv10_0 : all2 (fun Y ws => extOKM 60 T10 Y ws) (T9.sub 2 0).toL (W10 0) = true := by
  decide +kernel

theorem lv10_1 : all2 (fun Y ws => extOKM 60 T10 Y ws) (T9.sub 2 1).toL (W10 1) = true := by
  decide +kernel

theorem lv10_2 : all2 (fun Y ws => extOKM 60 T10 Y ws) (T9.sub 2 2).toL (W10 2) = true := by
  decide +kernel

theorem lv10_3 : all2 (fun Y ws => extOKM 60 T10 Y ws) (T9.sub 2 3).toL (W10 3) = true := by
  decide +kernel

theorem lvp10_0 : ∀ c, 0 ≤ c → c < 4 → all2 (fun Y ws => extOKM 60 T10 Y ws) (T9.sub 2 c).toL (W10 c) = true := by
  intro c h1 h2
  interval_cases c
  exacts [lv10_0, lv10_1, lv10_2, lv10_3]

end Simplicial.Cert.CertMB710
