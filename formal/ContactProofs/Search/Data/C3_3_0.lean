/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.T2
import ContactProofs.Search.Data.T3

namespace ContactProofs.Search

nodes D3_3_0 "0 1 f 0 443 0 1 0 0 6 1 0 0 0 0 1 1 1 c 1 0 0 0 0 1 1 1 c 1 0 0 0 0"

noncomputable def B3_3_0 : Bool :=
  runLow (nat_lit 3) (nat_lit 3) (nat_lit 1) (nat_lit 20) (nat_lit 1) T3_4 T2_3 D3_3_0 (nat_lit 0)
checked C3_3_0 : B3_3_0

end ContactProofs.Search
