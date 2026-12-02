import CertMB710T
import CertMB710W
import Mathlib.Tactic.IntervalCases

set_option Elab.async false
set_option maxHeartbeats 0

namespace Simplicial.Cert.CertMB710

open Simplicial.Cert

theorem lv11_0 : all2 (fun Y ws => extOKM 80 T11 Y ws) (T10.sub 1 0).toL (W11 0) = true := by
  decide +kernel

theorem lv11_1 : all2 (fun Y ws => extOKM 80 T11 Y ws) (T10.sub 1 1).toL (W11 1) = true := by
  decide +kernel

theorem lvp11_0 : ∀ c, 0 ≤ c → c < 2 → all2 (fun Y ws => extOKM 80 T11 Y ws) (T10.sub 1 c).toL (W11 c) = true := by
  intro c h1 h2
  interval_cases c
  exacts [lv11_0, lv11_1]

end Simplicial.Cert.CertMB710
