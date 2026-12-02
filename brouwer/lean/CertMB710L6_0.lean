import CertMB710T
import CertMB710W
import Mathlib.Tactic.IntervalCases

set_option Elab.async false
set_option maxHeartbeats 0

namespace Simplicial.Cert.CertMB710

open Simplicial.Cert

theorem lv6_0 : all2 (fun Y ws => extOKM 0 T6 Y ws) (T5.sub 3 0).toL (W6 0) = true := by
  decide +kernel

theorem lv6_1 : all2 (fun Y ws => extOKM 0 T6 Y ws) (T5.sub 3 1).toL (W6 1) = true := by
  decide +kernel

theorem lv6_2 : all2 (fun Y ws => extOKM 0 T6 Y ws) (T5.sub 3 2).toL (W6 2) = true := by
  decide +kernel

theorem lv6_3 : all2 (fun Y ws => extOKM 0 T6 Y ws) (T5.sub 3 3).toL (W6 3) = true := by
  decide +kernel

theorem lv6_4 : all2 (fun Y ws => extOKM 0 T6 Y ws) (T5.sub 3 4).toL (W6 4) = true := by
  decide +kernel

theorem lv6_5 : all2 (fun Y ws => extOKM 0 T6 Y ws) (T5.sub 3 5).toL (W6 5) = true := by
  decide +kernel

theorem lv6_6 : all2 (fun Y ws => extOKM 0 T6 Y ws) (T5.sub 3 6).toL (W6 6) = true := by
  decide +kernel

theorem lv6_7 : all2 (fun Y ws => extOKM 0 T6 Y ws) (T5.sub 3 7).toL (W6 7) = true := by
  decide +kernel

theorem lvp6_0 : ∀ c, 0 ≤ c → c < 8 → all2 (fun Y ws => extOKM 0 T6 Y ws) (T5.sub 3 c).toL (W6 c) = true := by
  intro c h1 h2
  interval_cases c
  exacts [lv6_0, lv6_1, lv6_2, lv6_3, lv6_4, lv6_5, lv6_6, lv6_7]

end Simplicial.Cert.CertMB710
