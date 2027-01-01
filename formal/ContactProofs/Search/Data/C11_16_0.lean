/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.T10
import ContactProofs.Search.Data.T11

namespace ContactProofs.Search

nodes D11_16_0 "0 0 4 39590 1 100102219d2a2990b635cf 391b0 1 1000c222190a29d2c5b5cf 38dd0 1 10008232150931d4d5b1cf
389f0 1 1000443214c74254e5b1af"

noncomputable def B11_16_0 : Bool :=
  runNodes (nat_lit 11) (nat_lit 48) (nat_lit 16) (nat_lit 0) (nat_lit 6) (.leaf (nat_lit 0)) T10_17 T10_16 D11_16_0 (nat_lit 0)
set_option maxRecDepth 20000 in
checked C11_16_0 : B11_16_0

end ContactProofs.Search
