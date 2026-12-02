import CertMB710T
import CertMB710W
import Mathlib.Tactic.IntervalCases

set_option Elab.async false
set_option maxHeartbeats 0

namespace Simplicial.Cert.CertMB710

open Simplicial.Cert

theorem lv3_0 : all2 (fun Y ws => extOKM 0 T3 Y ws) (T2.sub 0 0).toL (W3 0) = true := by
  decide +kernel

theorem lvp3_0 : ∀ c, 0 ≤ c → c < 1 → all2 (fun Y ws => extOKM 0 T3 Y ws) (T2.sub 0 c).toL (W3 c) = true := by
  intro c h1 h2
  interval_cases c
  exacts [lv3_0]

end Simplicial.Cert.CertMB710
