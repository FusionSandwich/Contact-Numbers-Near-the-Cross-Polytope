/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.T11
import ContactProofs.Search.Data.T12

namespace ContactProofs.Search

nodes D12_24_0 "5 408cc2 2 689fda d 0 a398a1c2504009c3 2401b1 1 1139f4d d 0 a124c30824839495 e38002 2 e3fe03 d 0
a1c4afc09cca4a60 40445c 4 1979b86 d 0 941c25009ca20cd6 c017ac 4 c4d7ec d 0 35a927298580cc04 0 1
3daf8 0 8b035a0a651127adaed63a0f8ce54"

noncomputable def B12_24_0 : Bool :=
  runNodes (nat_lit 12) (nat_lit 53) (nat_lit 24) (nat_lit 0) (nat_lit 1) (.leaf (nat_lit 0)) T11_25 T11_24 D12_24_0 (nat_lit 0)
set_option maxRecDepth 20000 in
checked C12_24_0 : B12_24_0

end ContactProofs.Search
