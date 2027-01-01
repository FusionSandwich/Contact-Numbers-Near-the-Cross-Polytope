/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Values.Checker
import ContactProofs.Values.Examples

/-! # Lower bounds in dimensions four to seven -/

namespace ContactProofs.Next
open Values.Cert

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem lower4_11 : 37 ∈ contactCounts 4 11 := sound _ _ _ _ point4_11_ok
theorem lower4_12 : 42 ∈ contactCounts 4 12 := sound _ _ _ _ point4_12_ok
theorem lower5_14 : 64 ∈ contactCounts 5 14 := sound _ _ _ _ point5_14_ok
theorem lower6_16 : 89 ∈ contactCounts 6 16 := sound _ _ _ _ point6_16_ok
theorem lower7_18 : 117 ∈ contactCounts 7 18 := sound _ _ _ _ point7_18_ok

end ContactProofs.Next
