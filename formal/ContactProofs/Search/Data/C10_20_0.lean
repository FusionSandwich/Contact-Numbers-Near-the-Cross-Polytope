/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.T9
import ContactProofs.Search.Data.T10

namespace ContactProofs.Search

nodes D10_20_0 "1 e3fd0 10 e3fd0 b 0 18a32080b90614 0 0"

noncomputable def B10_20_0 : Bool :=
  runNodes (nat_lit 10) (nat_lit 43) (nat_lit 20) (nat_lit 0) (nat_lit 0) T10_21 (.leaf (nat_lit 0)) T9_20 D10_20_0 (nat_lit 0)
set_option maxRecDepth 20000 in
checked C10_20_0 : B10_20_0

end ContactProofs.Search
