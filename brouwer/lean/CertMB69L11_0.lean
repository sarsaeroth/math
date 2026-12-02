import CertMB69T
import CertMB69W
import Mathlib.Tactic.IntervalCases

set_option Elab.async false
set_option maxHeartbeats 0

namespace Simplicial.Cert.CertMB69

open Simplicial.Cert

theorem lv11_0 : all2 (fun Y ws => extOKM 74 T11 Y ws) (T10.sub 2 0).toL (W11 0) = true := by
  decide +kernel

theorem lv11_1 : all2 (fun Y ws => extOKM 74 T11 Y ws) (T10.sub 2 1).toL (W11 1) = true := by
  decide +kernel

theorem lv11_2 : all2 (fun Y ws => extOKM 74 T11 Y ws) (T10.sub 2 2).toL (W11 2) = true := by
  decide +kernel

theorem lv11_3 : all2 (fun Y ws => extOKM 74 T11 Y ws) (T10.sub 2 3).toL (W11 3) = true := by
  decide +kernel

theorem lvp11_0 : ∀ c, 0 ≤ c → c < 4 → all2 (fun Y ws => extOKM 74 T11 Y ws) (T10.sub 2 c).toL (W11 c) = true := by
  intro c h1 h2
  interval_cases c
  exacts [lv11_0, lv11_1, lv11_2, lv11_3]

end Simplicial.Cert.CertMB69
