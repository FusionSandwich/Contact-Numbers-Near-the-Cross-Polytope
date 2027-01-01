/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.S2

namespace ContactProofs.Search

nodes K1_0 "0 1 2 0 1 0"

noncomputable def F1_0 : Bool :=
  run₄ (nat_lit 2) (nat_lit 1) (nat_lit 0) (nat_lit 1) S2 S1 K1_0 (nat_lit 0)

set_option maxRecDepth 20000 in
checked H1_0 : F1_0

end ContactProofs.Search
