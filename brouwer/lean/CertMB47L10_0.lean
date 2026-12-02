import CertMB47T
import CertMB47W
import Mathlib.Tactic.IntervalCases

set_option Elab.async false
set_option maxHeartbeats 0

namespace Simplicial.Cert.CertMB47

open Simplicial.Cert

theorem lv10_0 : all2 (fun Y ws => extOKM 58 T10 Y ws) (T9.sub 1 0).toL (W10 0) = true := by
  decide +kernel

theorem lv10_1 : all2 (fun Y ws => extOKM 58 T10 Y ws) (T9.sub 1 1).toL (W10 1) = true := by
  decide +kernel

theorem lvp10_0 : ∀ c, 0 ≤ c → c < 2 → all2 (fun Y ws => extOKM 58 T10 Y ws) (T9.sub 1 c).toL (W10 c) = true := by
  intro c h1 h2
  interval_cases c
  exacts [lv10_0, lv10_1]

end Simplicial.Cert.CertMB47
