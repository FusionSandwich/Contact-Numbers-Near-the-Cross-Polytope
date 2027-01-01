/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.T10
import ContactProofs.Search.Data.T11

namespace ContactProofs.Search

nodes D11_21_0 "0 0 2 3ca75 0 22a8068214e93297263a2f6ce90 3c695 0 3a8448214c93a97363e0e6ca91 2 8724 4 1a7f5 b 0
20e5154c11b804 88d4 4 25239f b 0 20612804f39166 0 2 3c274 0 208ea6215074a9727cdac74614 3c655 0
110ea521927429718518d749f3"

noncomputable def B11_21_0 : Bool :=
  runNodes (nat_lit 11) (nat_lit 48) (nat_lit 21) (nat_lit 0) (nat_lit 1) T11_22 T10_22 T10_21 D11_21_0 (nat_lit 0)
set_option maxRecDepth 20000 in
checked C11_21_0 : B11_21_0

end ContactProofs.Search
