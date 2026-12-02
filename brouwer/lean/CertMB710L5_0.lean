import CertMB710T
import CertMB710W
import Mathlib.Tactic.IntervalCases

set_option Elab.async false
set_option maxHeartbeats 0

namespace Simplicial.Cert.CertMB710

open Simplicial.Cert

theorem lv5_0 : all2 (fun Y ws => extOKM 0 T5 Y ws) (T4.sub 0 0).toL (W5 0) = true := by
  decide +kernel

theorem lvp5_0 : ∀ c, 0 ≤ c → c < 1 → all2 (fun Y ws => extOKM 0 T5 Y ws) (T4.sub 0 c).toL (W5 c) = true := by
  intro c h1 h2
  interval_cases c
  exacts [lv5_0]

end Simplicial.Cert.CertMB710
