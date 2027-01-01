/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.T2

namespace ContactProofs.Search

nodes D2_0_0 "0 1 1 0 0 0"

noncomputable def B2_0_0 : Bool :=
  runLow (nat_lit 2) (nat_lit 0) (nat_lit 0) (nat_lit 14) (nat_lit 1) T2_1 T2_0 D2_0_0 (nat_lit 0)
checked C2_0_0 : B2_0_0

end ContactProofs.Search
