/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.T5
import ContactProofs.Search.Data.T6

namespace ContactProofs.Search

nodes D6_6_0 "0 1 7f 0 22190a6 0"

noncomputable def B6_6_0 : Bool :=
  runLow (nat_lit 6) (nat_lit 6) (nat_lit 4) (nat_lit 46) (nat_lit 1) T6_7 T5_6 D6_6_0 (nat_lit 0)
checked C6_6_0 : B6_6_0

end ContactProofs.Search
