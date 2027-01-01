/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.T10
import ContactProofs.Search.Data.T11

namespace ContactProofs.Search

nodes D11_22_0 "1 100d24 4 119df6 c 0 424a2b1cc40c860 0 0"

noncomputable def B11_22_0 : Bool :=
  runNodes (nat_lit 11) (nat_lit 48) (nat_lit 22) (nat_lit 0) (nat_lit 0) T11_23 (.leaf (nat_lit 0)) T10_22 D11_22_0 (nat_lit 0)
set_option maxRecDepth 20000 in
checked C11_22_0 : B11_22_0

end ContactProofs.Search
