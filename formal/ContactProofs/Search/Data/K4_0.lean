/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.S2

namespace ContactProofs.Search

nodes K4_0 "0 5 10 0 8864 11 1 110c04 12 1 10c24 18 1 8864 14 1 8c44 0"

noncomputable def F4_0 : Bool :=
  run₄ (nat_lit 2) (nat_lit 4) (nat_lit 2) (nat_lit 2) S5 S4 K4_0 (nat_lit 0)

set_option maxRecDepth 20000 in
checked H4_0 : F4_0

end ContactProofs.Search
