import CertMB47T
import CertMB47W
import Mathlib.Tactic.IntervalCases

set_option Elab.async false
set_option maxHeartbeats 0

namespace Simplicial.Cert.CertMB47

open Simplicial.Cert

theorem lv6_0 : all2 (fun Y ws => extOKM 0 T6 Y ws) (T5.sub 2 0).toL (W6 0) = true := by
  decide +kernel

theorem lv6_1 : all2 (fun Y ws => extOKM 0 T6 Y ws) (T5.sub 2 1).toL (W6 1) = true := by
  decide +kernel

theorem lv6_2 : all2 (fun Y ws => extOKM 0 T6 Y ws) (T5.sub 2 2).toL (W6 2) = true := by
  decide +kernel

theorem lv6_3 : all2 (fun Y ws => extOKM 0 T6 Y ws) (T5.sub 2 3).toL (W6 3) = true := by
  decide +kernel

theorem lvp6_0 : ∀ c, 0 ≤ c → c < 4 → all2 (fun Y ws => extOKM 0 T6 Y ws) (T5.sub 2 c).toL (W6 c) = true := by
  intro c h1 h2
  interval_cases c
  exacts [lv6_0, lv6_1, lv6_2, lv6_3]

end Simplicial.Cert.CertMB47
