import CertMB47T
import CertMB47W
import Mathlib.Tactic.IntervalCases

set_option Elab.async false
set_option maxHeartbeats 0

namespace Simplicial.Cert.CertMB47

open Simplicial.Cert

theorem lv11_0 : all2 (fun Y ws => extOKM 78 T11 Y ws) (T10.sub 0 0).toL (W11 0) = true := by
  decide +kernel

theorem lvp11_0 : ∀ c, 0 ≤ c → c < 1 → all2 (fun Y ws => extOKM 78 T11 Y ws) (T10.sub 0 c).toL (W11 c) = true := by
  intro c h1 h2
  interval_cases c
  exacts [lv11_0]

end Simplicial.Cert.CertMB47
