/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.S2

namespace ContactProofs.Search

nodes K5_0 "0 10 2a 0 220465 29 0 2220065 30 1 110c85 22 1 219025 26 0 320445 23 0 4320025 25 0 2320045 21 1
2219005 31 0 2218085 20 2 110c85 28 1 111065 38 0 110c85 24 1 119045 2c 0 120865 34 0 118885 32 0
218485 0 0 3 24 3 110c85 22 3 208c85 21 3 2200c85 0"

noncomputable def F5_0 : Bool :=
  run₄ (nat_lit 2) (nat_lit 5) (nat_lit 4) (nat_lit 4) S6 S5 K5_0 (nat_lit 0)

set_option maxRecDepth 20000 in
checked H5_0 : F5_0

end ContactProofs.Search
