/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.T3
import ContactProofs.Search.Data.T4

namespace ContactProofs.Search

nodes D4_4_0 "0 1 1f 0 8864 0"

noncomputable def B4_4_0 : Bool :=
  runLow (nat_lit 4) (nat_lit 4) (nat_lit 2) (nat_lit 28) (nat_lit 1) T4_5 T3_4 D4_4_0 (nat_lit 0)
checked C4_4_0 : B4_4_0

end ContactProofs.Search
