/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.S2

namespace ContactProofs.Search

nodes K0_0 "0 1 1 0 0 0"

noncomputable def F0_0 : Bool :=
  run₄ (nat_lit 2) (nat_lit 0) (nat_lit 0) (nat_lit 1) S1 S0 K0_0 (nat_lit 0)

set_option maxRecDepth 20000 in
checked H0_0 : F0_0

end ContactProofs.Search
